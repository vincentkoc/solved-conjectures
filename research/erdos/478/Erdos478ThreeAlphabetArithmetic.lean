import Mathlib.Tactic

/-! # Endpoint-pair estimates for factorial transitions with three alphabets -/
namespace Erdos478.MixedTransitions

/-- A one-step factorial pair determines its index. A two-step pair permits at
most two indices. These three constraints handle unequal middle and final alphabets. -/
theorem unbalanced_power {a b c t : ℕ}
    (first : t≤a*b) (last : t≤b*c) (outer : t≤2*a*c)
    (unbalanced : c^2≤b ∨ b^2≤c) :
    t^6≤8*a^3*b^4*c^4 := by
  rcases unbalanced with small | small
  · calc t^6 = t^3*t^3 := by ring
         _ ≤ (2*a*c)^3*(b*c)^3 := Nat.mul_le_mul (Nat.pow_le_pow_left outer 3) (Nat.pow_le_pow_left last 3)
         _ = (8*a^3*b^3*c^4)*c^2 := by ring
         _ ≤ (8*a^3*b^3*c^4)*b := Nat.mul_le_mul_left _ small
         _ = _ := by ring
  · calc t^6 = t^3*t^3 := by ring
         _ ≤ (a*b)^3*(b*c)^3 := Nat.mul_le_mul (Nat.pow_le_pow_left first 3) (Nat.pow_le_pow_left last 3)
         _ = (a^3*b^4*c^3)*b^2 := by ring
         _ ≤ (a^3*b^4*c^3)*c := Nat.mul_le_mul_left _ small
         _ = a^3*b^4*c^4 := by ring
         _ ≤ _ := by linarith only [Nat.zero_le (a^3*b^4*c^4)]

/-- Above the incidence theorem's range, the field size already gives the desired power. -/
theorem supercritical_power {a b c t p : ℕ} (ha : 0<a) (ht : t≤p)
    (super : p^3≤(b*c)^2) : t^6≤a^3*b^4*c^4 := by
  calc t^6 ≤ p^6 := Nat.pow_le_pow_left ht 6
       _ = (p^3)^2 := by ring
       _ ≤ ((b*c)^2)^2 := Nat.pow_le_pow_left super 2
       _ = 1*(b^4*c^4) := by ring
       _ ≤ a^3*(b^4*c^4) := Nat.mul_le_mul_right _ (Nat.pow_pos ha)
       _ = _ := by ring

#print axioms unbalanced_power
#print axioms supercritical_power
end Erdos478.MixedTransitions
