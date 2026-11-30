import GoormaghtighRungeBase
import GoormaghtighOddWitnesses

/-! # Three ranges for the longer odd repunit length -/

namespace Goormaghtigh.OddLength
open Finset

/-- At the cutoff 2^(4m²), the base bounds meet when k=m. -/
theorem length_ranges {N x y k l m : ℕ} (hx : 2 ≤ x) (xy : x < y) (lt : l < k)
    (ex : repunit x (2*k+1)=N) (ey : repunit y (2*l+1)=N)
    (cap : N≤2^(4*m^2)) :
    k≤2*m^2 ∧ x≤4^k ∧
      (m ≤ k → k≤2*m → x≤2^(m+(2*m-k))) ∧
      (2*m ≤ k → x≤2^m) := by
  have power : x^(2*k)≤2^(4*m^2) := by
    apply le_trans _ cap
    rw [←ex]
    exact single_le_sum (f:=fun j ↦ x^j) (fun _ _ ↦ Nat.zero_le _)
      (mem_range.mpr (Nat.lt_succ_self _))
  have size : 2*k≤4*m^2 := (pow_le_pow_iff_right₀ (by decide : 1<(2:ℕ))).mp
    ((Nat.pow_le_pow_left hx _).trans power)
  have bound (t : ℕ) (e : 4*m^2 ≤ t*(2*k)) : x≤2^t := by
    apply (Nat.pow_le_pow_iff_left (by omega : 2*k≠0)).mp
    rw [←pow_mul]
    exact power.trans (Nat.pow_le_pow_right (by decide) e)
  refine ⟨by omega,smaller_base hx xy.le lt (ex.trans ey.symm),?_,?_⟩
  · intro low high
    apply bound
    have a : (m:ℤ)≤k := by exact_mod_cast low
    have b : (k:ℤ)≤2*m := by exact_mod_cast high
    zify [high]
    nlinarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]
  · intro low
    apply bound
    nlinarith only [Nat.mul_le_mul_left m low]

end Goormaghtigh.OddLength

#print axioms Goormaghtigh.OddLength.length_ranges
