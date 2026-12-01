import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic

/-! A binary height obstruction for Euler sums once all but one summand are even. -/

set_option pp.fullNames true

namespace EulerSumOfPowers.Height

/-- When two odd bases have congruent kth powers modulo 2^k, one of their two
signed differences is divisible by 2^(k-v₂(k)). -/
theorem dyadic_signed_difference {a b k : ℕ} (hab : a < b) (ha : Odd a) (hb : Odd b)
    (hk : k ≠ 0) (he : Even k) (h : 2^k ∣ b^k-a^k) :
    2^(k-padicValNat 2 k) ∣ b-a ∨ 2^(k-padicValNat 2 k) ∣ b+a := by
  have nz₁ : b-a ≠ 0 := by omega
  have nz₂ : b+a ≠ 0 := by omega
  have nz₃ : b^k-a^k ≠ 0 := Nat.sub_ne_zero_of_lt (Nat.pow_lt_pow_left hab hk)
  have par : 2 ∣ b-a := by obtain ⟨u,hu⟩ := ha; obtain ⟨v,hv⟩ := hb; omega
  have nb : ¬ 2 ∣ b := by obtain ⟨v,hv⟩ := hb; omega
  have lte := padicValNat.pow_two_sub_pow hab par nb hk he
  have big := (padicValNat_dvd_iff_le nz₃).mp h
  have side : padicValNat 2 (b-a) ≤ 1 ∨ padicValNat 2 (b+a) ≤ 1 := by
    by_contra! bad
    obtain ⟨u,hu⟩ := (padicValNat_dvd_iff_le nz₁).mpr (show 2 ≤ padicValNat 2 (b-a) by omega)
    obtain ⟨v,hv⟩ := (padicValNat_dvd_iff_le nz₂).mpr (show 2 ≤ padicValNat 2 (b+a) by omega)
    norm_num at hu hv
    obtain ⟨w,hw⟩ := hb
    omega
  rcases side with s|s
  · right
    exact (padicValNat_dvd_iff_le nz₂).mpr (by omega)
  · left
    exact (padicValNat_dvd_iff_le nz₁).mpr (by omega)

/-- The signed congruence prohibits a small right-hand base. -/
theorem dyadic_height {a b k : ℕ} (hab : a < b) (ha : Odd a) (hb : Odd b)
    (hk : k ≠ 0) (he : Even k) (h : 2^k ∣ b^k-a^k) :
    2^(k-padicValNat 2 k) < 2*b := by
  rcases dyadic_signed_difference hab ha hb hk he h with one|one
  · have := Nat.le_of_dvd (by omega : 0 < b-a) one
    omega
  · have := Nat.le_of_dvd (by omega : 0 < b+a) one
    omega

end EulerSumOfPowers.Height

#print axioms EulerSumOfPowers.Height.dyadic_signed_difference
#print axioms EulerSumOfPowers.Height.dyadic_height
