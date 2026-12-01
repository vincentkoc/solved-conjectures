import JugglerAncestorCohorts
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-! Select an even seed whose full predecessor cohort lies below the supplied cutoff. -/

set_option pp.fullNames true

namespace JugglerConjecture.EvenPreimages

theorem scale_at_cutoff {X : ℕ} (hX : 1000 ≤ X) :
    ∃ k m : ℕ, k = Nat.log 2 (Nat.log 1000 X) ∧ Even m ∧ 997 ≤ m ∧ m < 1000000 ∧
      (m + 1) ^ 2 ^ k ≤ X ∧ X < (m + 3) ^ 2 ^ k := by
  let L := Nat.log 1000 X
  let k := Nat.log 2 L
  have hL : 1 ≤ L := Nat.le_log_of_pow_le (by decide) (by simpa using hX)
  have hD : 2 ^ k ≠ 0 := by positivity
  let y := Nat.nthRoot (2 ^ k) X
  have hy : 1000 ≤ y := (Nat.le_nthRoot_iff hD).mpr
    (Nat.pow_le_of_le_log (by omega) (Nat.pow_log_le_self 2 (by omega : L ≠ 0)))
  have hlog : L + 1 ≤ 2 * 2 ^ k := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) L
    rw [pow_succ] at h
    dsimp [k]
    omega
  have hy' : y < 1000000 := by
    apply (Nat.nthRoot_lt_iff hD).mpr
    calc
      X < 1000 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) X
      _ ≤ 1000 ^ (2 * 2 ^ k) := Nat.pow_le_pow_right (by decide) hlog
      _ = 1000000 ^ 2 ^ k := by rw [pow_mul]; rfl
  let m := 2 * ((y - 1) / 2)
  have hm : m + 1 ≤ y := by dsimp [m]; omega
  have hm' : y + 1 ≤ m + 3 := by dsimp [m]; omega
  refine ⟨k, m, rfl, even_two_mul _, by omega, by omega, ?_, ?_⟩
  · exact (Nat.le_nthRoot_iff hD).mp hm
  · exact (Nat.lt_pow_nthRoot_add_one hD X).trans_le (Nat.pow_le_pow_left hm' _)

set_option exponentiation.threshold 2050 in
theorem short_gap_power {m : ℕ} (hm : 997 ≤ m) : (m + 3) ^ 1999 ≤ m ^ 2000 := by
  have hr : (m + 3) * 997 ≤ m * 1000 := by omega
  have hnum : (1000 : ℕ) ^ 1999 ≤ 997 ^ 2000 := by decide +kernel
  refine Nat.le_of_mul_le_mul_right (c := 997 ^ 1999) ?_ (by positivity)
  calc
    (m + 3) ^ 1999 * 997 ^ 1999 = ((m + 3) * 997) ^ 1999 := (mul_pow ..).symm
    _ ≤ (m * 1000) ^ 1999 := Nat.pow_le_pow_left hr _
    _ = m ^ 1999 * 1000 ^ 1999 := mul_pow ..
    _ ≤ m ^ 1999 * 997 ^ 2000 := Nat.mul_le_mul_left _ hnum
    _ = (m ^ 1999 * 997) * 997 ^ 1999 := by rw [pow_succ (997 : ℕ) 1999, Nat.mul_comm (997 ^ 1999) 997, Nat.mul_assoc]
    _ ≤ (m ^ 1999 * m) * 997 ^ 1999 := by gcongr
    _ = m ^ 2000 * 997 ^ 1999 := by rw [pow_succ m 1999]

#print axioms JugglerConjecture.EvenPreimages.scale_at_cutoff
#print axioms JugglerConjecture.EvenPreimages.short_gap_power

end JugglerConjecture.EvenPreimages
