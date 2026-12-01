import Erdos424LocalMultiplierPowers

/-! The two generated multipliers differ by exactly one local factor at two
and three, and by a unit at every other prime dividing the target modulus. -/

namespace Erdos424RamifiedProgressionSteps

open Erdos424LocalMultiplierPowers

theorem pow_period {a b n m : ℕ} (h : a^b ≡ 1 [MOD m]) (d : b ∣ n) :
    a^n ≡ 1 [MOD m] := by
  obtain ⟨k,rfl⟩ := d
  simpa [pow_mul] using h.pow k

theorem double_one {n m : ℕ} (h : 3^n ≡ 1 [MOD m]) : 2*second n ≡ 6 [MOD m] := by
  apply h.add_right_cancel
  rw [second_formula]
  exact ((h.pow 2).mul_left 6).add_right 1

theorem double_zero {n m : ℕ} (h : 3^n ≡ 0 [MOD m]) : 2*second n ≡ 1 [MOD m] := by
  apply h.add_right_cancel
  rw [second_formula]
  exact ((h.pow 2).mul_left 6).add_right 1

theorem small_primes {n : ℕ} (h : 6 ∣ n) (hn : 2 ≤ n) :
    first n ≡ 1 [MOD 4] ∧ second n ≡ 3 [MOD 4] ∧
      first n ≡ 2 [MOD 9] ∧ second n ≡ 5 [MOD 9] := by
  have h8 := double_one (pow_period (show 3^6 ≡ 1 [MOD 8] by decide) h)
  have h9 := pow_period (show 2^6 ≡ 1 [MOD 9] by decide) h
  have hz : 3^n ≡ 0 [MOD 9] := Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 3 hn)
  have h9' := double_zero hz
  have h4 : 2^n ≡ 0 [MOD 4] := Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 hn)
  rw [first_formula]
  unfold Nat.ModEq at *
  omega

theorem other_primes {n p : ℕ} (hp : p.Prime) (hbig : 3 < p) (hn : p-1 ∣ n) :
    first n ≡ 2 [MOD p] ∧ second n ≡ 3 [MOD p] := by
  have c2 : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have c3 : p.Coprime 3 := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hbig)
  have h2 := pow_period (Nat.ModEq.pow_card_sub_one_eq_one hp c2.symm) hn
  have h3 := pow_period (Nat.ModEq.pow_card_sub_one_eq_one hp c3.symm) hn
  constructor
  · rw [first_formula]
    exact h2.add_right 1
  · exact Nat.ModEq.cancel_left_of_coprime c2 (double_one h3)

end Erdos424RamifiedProgressionSteps

#print axioms Erdos424RamifiedProgressionSteps.pow_period
#print axioms Erdos424RamifiedProgressionSteps.double_one
#print axioms Erdos424RamifiedProgressionSteps.double_zero
#print axioms Erdos424RamifiedProgressionSteps.small_primes
#print axioms Erdos424RamifiedProgressionSteps.other_primes
