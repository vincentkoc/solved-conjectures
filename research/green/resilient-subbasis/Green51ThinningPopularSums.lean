import Green51SimultaneousSampling

/-! # Finite simultaneous extraction from popular sums -/

open scoped Pointwise

open Finset Real Green50Downsets Green51PopularLayers
open scoped Classical Pointwise
namespace Green51SparseReliability

theorem sparse_multiplicities {n : ℕ} (A D : Finset (Cube n)) (j : ℕ) {s : ℝ} (hs : 0<s)
    (rich : ∀ z∈D,s ≤ (representatives A z).card) (hjs : (j : ℝ) ≤ s) :
    ∃ B ⊆ A,(∀ z∈D,j≤(representatives B z).card) ∧
      (B.card:ℝ) ≤ 2*A.card*sqrt (4*((j:ℝ)+n+1)/s)+1 := by
  let p := sqrt (4*((j:ℝ)+n+1)/s)
  have pos : 0≤p := Real.sqrt_nonneg _
  by_cases large : 1≤p
  · refine ⟨A,Subset.rfl,fun z h => ?_,?_⟩
    · exact_mod_cast hjs.trans (rich z h)
    · change (A.card:ℝ) ≤ 2*A.card*p+1
      nlinarith only [mul_nonneg (show 0 ≤ (A.card:ℝ) by positivity) (sub_nonneg.mpr large),show 0≤(A.card:ℝ) by positivity]
  · have hp : p∈Set.Icc 0 1 := ⟨pos,(lt_of_not_ge large).le⟩
    have cost (z) (hz : z∈D) : below A p z j ≤ ((2:ℝ)^n)⁻¹/2 := by
      have sq : p^2=4*((j:ℝ)+n+1)/s := Real.sq_sqrt (by positivity)
      have f := mul_le_mul_of_nonneg_left (rich z hz) (sq_nonneg p)
      have lower := (eq_div_iff hs.ne').mp sq
      have exp_le : (j:ℝ)-p^2*(representatives A z).card/4 ≤ -((n:ℝ)+1) := by linarith
      have growth : (2:ℝ)^(n+1) ≤ exp ((n:ℝ)+1) := by
        rw [show (n:ℝ)+1=((n+1:ℕ):ℝ)*1 by push_cast;ring,Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp (1:ℝ)]) _
      have inv := inv_anti₀ (show 0<(2:ℝ)^(n+1) by positivity) growth
      refine (rare_after_sampling A p hp z j).trans ((Real.exp_le_exp.mpr exp_le).trans ?_)
      rw [Real.exp_neg]
      exact inv.trans_eq (by rw [pow_succ];ring)
    have mass := sum_le_sum cost
    simp only [sum_const,nsmul_eq_mul] at mass
    have total : (D.card:ℝ) ≤ (2:ℝ)^n := by
      exact_mod_cast (show D.card≤2^n by simpa [Cube] using card_le_univ D)
    have upper := mass.trans (mul_le_mul_of_nonneg_right total (show 0≤((2:ℝ)^n)⁻¹/2 by positivity))
    rw [show (2:ℝ)^n*(((2:ℝ)^n)⁻¹/2)=1/2 by field_simp] at upper
    obtain ⟨B,sub,yes,bound⟩ := simultaneous_sample A D j hp upper
    exact ⟨B,sub,yes,bound.le⟩

end Green51SparseReliability

#print axioms Green51SparseReliability.sparse_multiplicities
