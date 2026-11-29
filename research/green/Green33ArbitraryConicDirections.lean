import Green33ConicNormalizedLimit
import Green33ConicDensityCertificate
import Green33HyperbolaDirectionCriterion

/-! Near-extremal prime-plane direction sets supported up to sparse errors on an
arbitrary moving conic are equivalent to the cyclic Green 33 endpoint. -/

open Filter Finset Green33MaximalOrders Green33StrictReduction Green33Hyperbola
open scoped Topology Classical

namespace Green33AffineSecants

/-- A nonzero equation of degree at most two may vary with the prime. Count all
p+1 directions, including the vertical direction; ignore o(p) missing directions
and permit o(√p) exceptional points. -/
def AlmostConicDirections : Prop :=
  ∃ Q : ℕ → PrimePeriod, Tendsto (fun n => (Q n).period.val) atTop atTop ∧
    ∃ P : (n : ℕ) → Finset (PrimeField (Q n).period × PrimeField (Q n).period),
    ∃ C : (n : ℕ) → Equation (PrimeField (Q n).period), (∀ n, (C n).Nonzero) ∧
      Tendsto (fun n => ((P n).card:ℝ)/Real.sqrt (((Q n).period:ℝ)+1)) atTop (𝓝 (Real.sqrt 2)) ∧
      Tendsto (fun n => (((C n).outside (Q n).period (P n)).card:ℝ)/Real.sqrt (((Q n).period:ℝ)+1))
        atTop (𝓝 0) ∧
      Tendsto (fun n => ((directions (P n))ᶜ.card:ℝ)/(((Q n).period:ℝ)+1)) atTop (𝓝 0)

theorem green_to_conics (h : OrdinaryLimit) : AlmostConicDirections := by
  classical
  obtain ⟨Q,grow,P,sz,full⟩ := green_to_full_directions h
  let C (n : ℕ) : Equation (PrimeField (Q n).period) := ⟨0,1,0,0,0,-1⟩
  refine ⟨Q,grow,P,C,fun n => Or.inr (Or.inl one_ne_zero),sz,?_,?_⟩
  · have eq (n : ℕ) : (C n).outside (Q n).period (P n)=outliers (P n) := by
      ext v
      simp [Equation.outside,Equation.eval,C,outliers,← sub_eq_add_neg,sub_eq_zero]
    simp_rw [eq]
    apply (sqrt_normalization grow _ _).mp
    have lim := (Real.tendsto_sqrt_atTop.comp
        ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp grow)).const_div_atTop (1:ℝ)
    apply squeeze_zero (fun _ => by positivity) _ lim
    exact fun n => div_le_div_of_nonneg_right (by exact_mod_cast (full n).2) (Real.sqrt_nonneg _)
  · simp [fun n => directions_full (full n).1]

theorem conics_to_green (h : AlmostConicDirections) : OrdinaryLimit := by
  classical
  obtain ⟨Q,grow,P,C,nz,sz,off,miss⟩ := h
  let p (n : ℕ) : ℝ := ((Q n).period:ℝ)+1
  have pos (n : ℕ) : 0<p n := by dsimp [p];positivity
  have inf : Tendsto p atTop atTop :=
    (((tendsto_natCast_atTop_atTop (R:=ℝ)).comp grow).atTop_add tendsto_const_nhds)
  have hi := inf.const_div_atTop (1:ℝ)
  apply green_iff_orderConstant.mpr
  apply limit_of_alternatives sz off miss hi
  filter_upwards [(tendsto_atTop.mp grow) 2] with n large
  let N := (Q n).period
  have odd : (2:PrimeField N)≠0 := by
    intro zero
    have dvd := (ZMod.natCast_eq_zero_iff 2 (N.val+1)).mp (by exact_mod_cast zero)
    have le := Nat.le_of_dvd (by decide : 0<2) dvd
    change 2≤N.val at large
    omega
  have alt := conic_density_certificate N odd (C n) (nz n) (P n)
  let k := (P n).card
  let r := ((C n).outside N (P n)).card
  let d := (directions (P n))ᶜ.card
  have alt' : 4*(p n+1)≤(k:ℝ)^2+8+4*((d:ℝ)+(r:ℝ)*k) ∨
      p n-1 ≤ orderConstant*((k:ℝ)+2*Real.sqrt ((d:ℝ)+(r:ℝ)*k))^2 := by
    have ident : ((N.val+2:ℕ):ℝ)=p n+1 := by dsimp [p,N];push_cast;ring
    have order : p n-1=(N:ℝ) := by dsimp [p,N];ring
    rw [←ident,order]
    rcases alt with thin|seed
    · left
      simp only [card_compl] at thin
      dsimp [d]
      simp only [card_compl]
      exact_mod_cast thin
    · right
      simp only [card_compl] at seed
      dsimp [d]
      simp only [card_compl]
      push_cast at seed
      exact seed
  have bound := normalize_alternative (pos n) (by positivity : 0≤(d:ℝ))
    (by positivity : 0≤(r:ℝ)) (by positivity : 0≤(k:ℝ)) alt'
  simpa only [← mul_div_assoc, mul_one, d, card_compl] using bound

theorem green_iff_arbitrary_conic_directions : OrdinaryLimit ↔ AlmostConicDirections :=
  ⟨green_to_conics,conics_to_green⟩

end Green33AffineSecants

#print axioms Green33AffineSecants.green_to_conics
#print axioms Green33AffineSecants.conics_to_green
#print axioms Green33AffineSecants.green_iff_arbitrary_conic_directions
