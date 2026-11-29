import Green33ReflectionEnergyLimit
import Green33ReflectionUndirectedEndpoint

/-! Ordinary odd-order sum bases and the undirected degree–diameter endpoint. -/
namespace Green33PolynomialReflection
open Finset Filter Green33ReflectionRigidity Green33TranslateOverlap Green33UndirectedOrders
open Green33BipartiteEnergy Green33Multiplicity
open scoped Pointwise Topology

/-- A window family at odd orders implies both the original Green statement
and attainment of the undirected asymptotic order bound. -/
theorem odd_window_imp {N : ℕ→ℕ+} (A : ∀ i,Finset (ZMod (N i)))
    (grow : Tendsto (fun i => (N i:ℕ)) atTop atTop)
    (odd : ∀ i,Odd (N i).val) (full : ∀ i,A i+A i=univ)
    (window : Tendsto (fun i => (((A i).card:ℝ)-Real.sqrt 2*Real.sqrt (N i))/
      (N i:ℝ)^((1:ℝ)/10)) atTop (𝓝 0)) :
    (∀ ε : ℝ, 0<ε → ∃ᶠ q : ℕ+ in atTop, ∃ B : Finset (ZMod q), B+B=univ ∧
      |(B.card:ℝ)/Real.sqrt q-Real.sqrt 2|<ε) ∧ undirectedConstant=1/2 := by
  refine ⟨?_,undirected_endpoint A grow odd full window⟩
  have size := (window_parameters A grow full window).1
  intro ε ep
  apply frequently_atTop.mpr
  intro b
  obtain ⟨i,large,close⟩ := ((grow.eventually (eventually_ge_atTop b.val)).and ((Metric.tendsto_nhds.mp size) ε ep)).exists
  exact ⟨N i,large,A i,full i,by simpa only [Real.dist_eq] using close⟩

/-- An undirected limit strictly below one half would require a positive
multiple of q^(1/10) additional labels in all sufficiently large odd cyclic bases. -/
theorem gap_of_undirected_lt (sub : undirectedConstant<1/2) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ q : ℕ+ in atTop, Odd q.val → ∀ A : Finset (ZMod q), A+A=univ →
      Real.sqrt 2*Real.sqrt q+c*(q:ℝ)^((1:ℝ)/10)≤A.card := by
  by_contra! bad
  have W (n : ℕ) : ∃ q : ℕ+, n≤q.val ∧ Odd q.val ∧ ∃ A : Finset (ZMod q), A+A=univ ∧
      (A.card:ℝ)<Real.sqrt 2*Real.sqrt q+(1/((n:ℝ)+1))*(q:ℝ)^((1:ℝ)/10) := by
    have often := bad (1/((n:ℝ)+1)) (by positivity)
    obtain ⟨q,large,o,A,full,near⟩ := frequently_atTop.mp often (Nat.succPNat n)
    exact ⟨q,(Nat.le_succ n).trans large,o,A,full,near⟩
  choose N large odd A full near using W
  have grow := tendsto_atTop_mono large tendsto_id
  let v i := (N i:ℝ)^((1:ℝ)/10)
  have qp i : 0<(N i:ℝ) := by exact_mod_cast (N i).pos
  have vp i : 0<v i := Real.rpow_pos_of_pos (qp i) _
  have vg : Tendsto v atTop atTop := (tendsto_rpow_atTop (by norm_num : 0<(1:ℝ)/10)).comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp grow)
  have lower (i) : Real.sqrt 2*Real.sqrt (N i)≤(A i).card+1 := by
    have c := tail_charge (A i)
    rw [full,card_univ,ZMod.card] at c
    have b : 2*(N i:ℝ)≤((A i).card:ℝ)^2+(A i).card := by
      exact_mod_cast ((Nat.le_add_left ..).trans c)
    have sq : (Real.sqrt 2*Real.sqrt (N i))^2=2*(N i:ℝ) := by
      rw [mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (qp i).le]
    apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
    nlinarith only [sq,b,Nat.cast_nonneg (α:=ℝ) (A i).card]
  have window : Tendsto (fun i => (((A i).card:ℝ)-Real.sqrt 2*Real.sqrt (N i))/v i) atTop (𝓝 0) := by
    have bot := (tendsto_const_nhds (x:=(-1:ℝ))).div_atTop vg
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le bot tendsto_one_div_add_atTop_nhds_zero_nat
    · intro i
      exact div_le_div_of_nonneg_right (by linarith only [lower i]) (vp i).le
    · intro i
      apply (div_le_iff₀ (vp i)).mpr
      have b := near i
      change _< _+1/((i:ℝ)+1)*v i at b
      linarith
  exact (ne_of_lt sub) (undirected_endpoint A grow odd full window)

/-- At any orders in the full-basis window, ordered energy is (6+o(1))q
and the off-zero squared difference discrepancy from two is o(q). -/
theorem window_energy {N : ℕ→ℕ+} (A : ∀ i,Finset (ZMod (N i)))
    (grow : Tendsto (fun i => (N i:ℕ)) atTop atTop) (full : ∀ i,A i+A i=univ)
    (window : Tendsto (fun i => (((A i).card:ℝ)-Real.sqrt 2*Real.sqrt (N i))/
      (N i:ℝ)^((1:ℝ)/10)) atTop (𝓝 0)) :
    Tendsto (fun i => variance (A i)/(N i:ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun i => (∑ t,(reps (A i) t:ℝ)^2)/(N i:ℝ)) atTop (𝓝 6) := by
  obtain ⟨size,_,cost⟩ := window_parameters A grow full window
  exact critical_energy A grow size (by simp [full]) cost

#print axioms odd_window_imp
#print axioms gap_of_undirected_lt
#print axioms window_energy
end Green33PolynomialReflection
