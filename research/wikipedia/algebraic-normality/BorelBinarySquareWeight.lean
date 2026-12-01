import BorelRadicalDigitWeights

/-! In a binary square the two equal cross terms require a single bit before carrying. -/

set_option pp.fullNames true

namespace AlgebraicNormality.RadicalDigits

theorem binary_square (m : ℕ) : 2 * weight 2 (m^2) ≤ weight 2 m * (weight 2 m + 1) := by
  induction m using Nat.strong_induction_on with
  | h m earlier =>
    obtain rfl | hm := eq_or_ne m 0
    · simp [weight]
    let u := m / 2
    have hrec := earlier u (Nat.div_lt_self (Nat.pos_of_ne_zero hm) (by decide : 1 < 2))
    have rem : m % 2 < 2 := Nat.mod_lt _ (by decide)
    have eq : m % 2 + 2 * u = m := Nat.mod_add_div m 2
    have wm := weight_split (b := 2) (by decide) m
    change weight 2 m = m % 2 + weight 2 u at wm
    rcases (show m % 2 = 0 ∨ m % 2 = 1 by omega) with h0 | h1
    · have me : m = 2*u := by omega
      have sq : m^2 = 2*(2*(u^2)) := by rw [me]; ring
      rw [sq, weight_shift (by decide : 2 ≤ 2), weight_shift (by decide : 2 ≤ 2), wm, h0, zero_add]
      exact hrec
    · have me : m = 1 + 2*u := by omega
      have sq : m^2 = 1 + 2*(2*(u^2+u)) := by rw [me]; ring
      have ws := weight_split (b := 2) (by decide) (1 + 2*(2*(u^2+u)))
      simp [Nat.add_mul_div_left] at ws
      have shift := weight_shift (b := 2) (by decide) (u^2+u)
      have sum := weight_add (b := 2) (by decide) (u^2) u
      rw [sq, wm, h1]
      nlinarith

#print axioms AlgebraicNormality.RadicalDigits.binary_square

end AlgebraicNormality.RadicalDigits
