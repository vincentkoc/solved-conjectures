import Green22QuantitativeCharacters

/-! # An explicit dyadic upper bound for character approximation times -/

open Green22QuantitativeCharacters

namespace Green22CharacterHeight

theorem factorial_le_two_pow_sq (M : ℕ) : M.factorial ≤ 2^(M^2) := by
  calc
    M.factorial ≤ M^M := Nat.factorial_le_pow M
    _ ≤ (2^M)^M := Nat.pow_le_pow_left (le_of_lt (Nat.lt_two_pow_self)) _
    _ = _ := by rw [← pow_mul, sq]

theorem height_exponent_bound (M : ℕ) :
    16 + (M+1) + M^2*(exponent M+1)*2 ≤ 100000*(M+1)^4 := by
  simp only [exponent]
  nlinarith only [Nat.zero_le M, Nat.zero_le (M^2), Nat.zero_le (M^3), Nat.zero_le (M^4)]

theorem height_le (M : ℕ) : height M ≤ (2:ℝ) ^ (100000*(M+1)^4) := by
  unfold height
  exact_mod_cast (show 65536*(M+1)*(radius M)^2 ≤ 2^(100000*(M+1)^4) from by
    have hR : radius M ^ 2 ≤ 2^(M^2*(exponent M + 1)*2) := by
      calc
        _ ≤ ((2^(M^2))^(exponent M+1))^2 :=
          Nat.pow_le_pow_left (Nat.pow_le_pow_left (factorial_le_two_pow_sq M) _) _
        _ = _ := by rw [← pow_mul, ← pow_mul, Nat.mul_assoc]
    calc
      65536 * (M+1) * radius M ^ 2 ≤ 2^16 * 2^(M+1) * 2^(M^2*(exponent M+1)*2) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (le_of_lt Nat.lt_two_pow_self)) hR
      _ = 2^(16 + (M+1) + M^2*(exponent M+1)*2) := by rw [← pow_add, ← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (height_exponent_bound M))

#print axioms height_le
end Green22CharacterHeight
