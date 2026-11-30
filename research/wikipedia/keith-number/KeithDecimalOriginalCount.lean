import KeithDecimalReciprocals

/-! # Counting original decimal Keith numbers through an arbitrary cutoff -/

open Finset Real
namespace KeithNumber.DecimalCounts

theorem original_type : (type_of% KeithNumber.keith_numbers_infinite) ↔
    {n : ℕ | KeithNumber.IsKeithNumber n}.Infinite := Iff.rfl

theorem original_count {s : ℝ} (hs : 8 < (10:ℝ)^s) :
    ∃ C : ℝ, 0<C ∧ ∀ X : ℕ, 1≤X →
      ({n : ℕ | n≤X ∧ KeithNumber.IsKeithNumber n}.ncard:ℝ) ≤ C*(X:ℝ)^s := by
  classical
  let C := ∑' n, weight s n
  have nonneg (n : ℕ) : 0 ≤ weight s n := by unfold weight; split <;> positivity
  have cn : 0 ≤ C := tsum_nonneg nonneg
  refine ⟨C+1,by linarith,?_⟩
  intro X xp
  let S := (range (X+1)).filter KeithNumber.IsKeithNumber
  have id : {n : ℕ | n≤X ∧ KeithNumber.IsKeithNumber n} = ↑S := by
    ext n
    simp [S,Nat.lt_succ_iff]
  rw [id,Set.ncard_coe_finset]
  have pos : 0 < (X:ℝ)^s := rpow_pos_of_pos (by exact_mod_cast (show 0<X by omega)) _
  have sn : 0 ≤ s := by
    by_contra! neg
    linarith only [hs,rpow_le_one_of_one_le_of_nonpos (by norm_num : (1:ℝ)≤10) neg.le]
  have each (n : ℕ) (hn : n ∈ S) : ((X:ℝ)^s)⁻¹ ≤ weight s n := by
    obtain ⟨mem,hK⟩ := mem_filter.mp hn
    have up := Nat.le_of_lt_succ (mem_range.mp mem)
    have np : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by have := hK.2.1; omega)
    rw [weight,if_pos hK]
    exact (inv_le_inv₀ pos (rpow_pos_of_pos np _)).mpr
      (rpow_le_rpow np.le (by exact_mod_cast up) sn)
  have b := (sum_le_sum each).trans ((summable_decimal_powers hs).sum_le_tsum S (fun i _ ↦ nonneg i))
  simp only [sum_const,nsmul_eq_mul,←div_eq_mul_inv] at b
  exact ((div_le_iff₀ pos).mp b).trans (mul_le_mul_of_nonneg_right (by linarith : C≤C+1) pos.le)

end KeithNumber.DecimalCounts

#print axioms KeithNumber.DecimalCounts.original_type
#print axioms KeithNumber.DecimalCounts.original_count
