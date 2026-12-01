import Erdos133NearMooreOrbitProfile

/-! Apply the finite defect inequality along arbitrary growing graph orders.
The last theorem specializes degree budgets to the original Erdős 133
minimum and accepts its asymptotic statement as an explicit input. -/

open Filter Topology Asymptotics Erdos133InducedCayleyWalks Erdos133NearMooreOrbitProfile

namespace Erdos133ExtremalOrbitDensity

variable (N : ℕ → ℕ) (A : ℕ → Type*) [(i : ℕ) → AddCommGroup (A i)]
  [(i : ℕ) → Fintype (A i)] [(i : ℕ) → DecidableEq (A i)]
  (G : (i : ℕ) → SimpleGraph (Fin (N i))) [(i : ℕ) → DecidableRel (G i).Adj]
  (e : (i : ℕ) → A i ↪ Fin (N i)) (S : (i : ℕ) → Finset (A i))

theorem near_optimal (d : ℕ → ℕ) (growing : Tendsto N atTop atTop)
    (ratio : Tendsto (fun i => (d i:ℝ)/Real.sqrt (N i)) atTop (𝓝 1))
    (bound : ∀ i x,(G i).degree x ≤ d i) (diam : ∀ i,(G i).diam=2)
    (rel : ∀ i x y,(e i x=e i y ∨ (G i).Adj (e i x) (e i y)) ↔ y-x∈S i) :
    Tendsto (fun i => (Fintype.card (A i):ℝ)/N i) atTop (𝓝 0) := by
  let D := fun i => (d i:ℝ)+1
  let R := fun i => Real.sqrt (N i)
  have npos (i : ℕ) : 0 < (N i:ℝ) := by
    exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) (e i 0).isLt
  have rpos (i : ℕ) : 0 < R i := Real.sqrt_pos.mpr (npos i)
  have rsq (i : ℕ) : (R i)^2=(N i:ℝ) := Real.sq_sqrt (npos _).le
  have ri : Tendsto R atTop atTop := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp growing)
  have dr : Tendsto (fun i => D i/R i) atTop (𝓝 1) := by
    simpa only [D,R,add_div,one_div,Function.comp_def,add_zero] using
      ratio.add (tendsto_inv_atTop_zero.comp ri)
  have di : Tendsto D atTop atTop := (dr.pos_mul_atTop zero_lt_one ri).congr (fun i =>
    div_mul_cancel₀ _ (rpos i).ne')
  have opt : Tendsto (fun i => (N i:ℝ)/(D i)^2) atTop (𝓝 1) := by
    have inv := (dr.inv₀ (by norm_num)).pow 2
    simpa only [one_pow,inv_one,Pi.inv_apply,inv_div,div_pow,rsq] using inv
  apply density_vanishes _ D (fun i => (N i:ℝ)) (fun _ => by positivity) (fun _ => by dsimp [D]; positivity) di opt
  intro i
  have mass : ((Fintype.card (A i):ℝ)/N i)*Fintype.card (Fin (N i))=Fintype.card (A i) := by
    rw [Fintype.card_fin,div_mul_cancel₀ _ (npos i).ne']
  simpa only [D,Fintype.card_fin] using
    induced_density (G i) (d i) (e i) (S i) (bound i) (diam i) (rel i) _ mass

theorem canonical_minimizers (asymp : type_of% @Erdos133.erdos_133.variants.asymptotic)
    (growing : Tendsto N atTop atTop)
    (witness : ∀ i,(G i).CliqueFree 3 ∧ (G i).diam=2 ∧ ∀ x,(G i).degree x ≤ Erdos133.f (N i))
    (rel : ∀ i x y,(e i x=e i y ∨ (G i).Adj (e i x) (e i y)) ↔ y-x∈S i) :
    Tendsto (fun i => (Fintype.card (A i):ℝ)/N i) atTop (𝓝 0) := by
  have nz : ∀ᶠ n : ℕ in atTop, Real.sqrt (n:ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))).ne'
  have ratio := (isEquivalent_iff_tendsto_one nz).mp asymp
  exact near_optimal N A G e S (fun i => Erdos133.f (N i)) growing (ratio.comp growing)
    (fun i => (witness i).2.2) (fun i => (witness i).2.1) rel

end Erdos133ExtremalOrbitDensity
