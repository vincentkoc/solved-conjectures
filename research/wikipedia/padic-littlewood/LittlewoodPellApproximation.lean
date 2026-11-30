import LittlewoodPellOrbitBounds

/-! Quantitative p-adic Littlewood approximation for real quadratic surds. -/
noncomputable section
open Filter Pell Real
open scoped Topology
namespace LittlewoodConjecture.QuadraticPell

theorem surd_approximants {p c : ℕ} (hp : p.Prime) (hc : 0 < c) {d : ℤ}
    (hd : 0 < d) (ns : ¬ IsSquare d) (A B : ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ∃ n : ℕ, N < n ∧
      Real.log n * mixed p (surd A B c d) n ≤ C := by
  obtain ⟨a,ax,ay,div⟩ := divisible_seed hd ns hp
  have hx : 0 < a.x := by omega
  let M := (c:ℝ)*|(B:ℝ)|
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have ea : 1 ≤ eigenvalue a := by
    unfold eigenvalue
    have z : 1 ≤ (a.x:ℝ) := by exact_mod_cast ax.le
    have := mul_nonneg (by exact_mod_cast ay.le : (0:ℝ)≤a.y) (Real.sqrt_nonneg (d:ℝ))
    linarith
  have lc := Real.log_nonneg (show (1:ℝ)≤c by exact_mod_cast hc)
  have leig := Real.log_nonneg ea
  refine ⟨(Real.log c+Real.log (eigenvalue a))*M, mul_nonneg (add_nonneg lc leig) hM,?_⟩
  intro k
  let n := denominator c p a k
  have hn := denom_bounds hp hc hd a hx ay div k
  have mu := mixed_bound hp hc hd a hx ay div A B k
  have pk : 1 ≤ (p:ℝ)^k := one_le_pow₀ (by exact_mod_cast hp.one_lt.le)
  have pp : 0 < (p:ℝ)^k := lt_of_lt_of_le zero_lt_one pk
  refine ⟨n,hn.1,?_⟩
  have bound := mul_le_mul hn.2.2 mu (mixed_nonneg _ _ _) (add_nonneg lc (mul_nonneg pp.le leig))
  apply bound.trans
  change (Real.log c + (p:ℝ)^k * Real.log (eigenvalue a)) * (M / (p:ℝ)^k) ≤ _
  rw [←mul_div_assoc]
  apply (div_le_iff₀ pp).mpr
  nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right pk lc) hM]

theorem liminf_of_approximants {f : ℕ → ℝ} (nonneg : ∀ n, 0 ≤ f n) {C : ℝ}
    (witness : ∀ N : ℕ, ∃ n : ℕ, N < n ∧ Real.log n * f n ≤ C) :
    atTop.liminf f = 0 := by
  have freq (ε : ℝ) (positive : 0 < ε) : ∃ᶠ n in atTop, f n ≤ ε := by
    apply frequently_atTop.mpr
    intro N
    have grow : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    obtain ⟨K,hK⟩ := eventually_atTop.mp (grow.eventually (eventually_gt_atTop (max 0 (C/ε))))
    obtain ⟨n,hn,hnC⟩ := witness (max N K)
    have bound := hK n ((le_max_right N K).trans hn.le)
    have hlog : 0 < Real.log n := (le_max_left _ _).trans_lt bound
    have he : C/ε < Real.log n := (le_max_right _ _).trans_lt bound
    refine ⟨n,(le_max_left _ _).trans hn.le,?_⟩
    exact le_of_lt ((lt_of_mul_lt_mul_left (hnC.trans_lt (by
      simpa only [mul_comm] using (div_lt_iff₀ positive).mp he)) hlog.le))
  apply le_antisymm
  · apply le_of_forall_gt_imp_ge_of_dense
    intro ε hε
    exact liminf_le_of_frequently_le (freq ε hε) ⟨0,Filter.eventually_map.mpr (Eventually.of_forall nonneg)⟩
  · exact le_liminf_of_le (.of_frequently_le (freq 1 zero_lt_one)) (Eventually.of_forall nonneg)

theorem original_surd {p c : ℕ} (hp : p.Prime) (hc : 0 < c) {d : ℤ}
    (hd : 0 < d) (ns : ¬ IsSquare d) (A B : ℤ) :
    atTop.liminf (fun n : ℕ ↦ n * padicNorm p n * distToNearestInt (n*surd A B c d)) = 0 := by
  obtain ⟨_,_,h⟩ := surd_approximants hp hc hd ns A B
  exact liminf_of_approximants (mixed_nonneg _ _) h

#print axioms LittlewoodConjecture.QuadraticPell.surd_approximants
#print axioms LittlewoodConjecture.QuadraticPell.liminf_of_approximants
#print axioms LittlewoodConjecture.QuadraticPell.original_surd
end LittlewoodConjecture.QuadraticPell
