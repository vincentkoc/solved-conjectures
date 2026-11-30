import Mathlib.Tactic

/-! # Binary exponents for the sparse graph sample -/

open scoped Pointwise

namespace Green51SparseFlatMatchings

theorem crowd_powers (m k : ℕ) (small : 4*k ≤ m+3) :
    let d := 2*m+6
    let b := 4*(k+3)
    8*2^(d*(k+1))*(2^d*(2^k)^b) ≤ (2^(m+6))^b := by
  dsimp only
  rw [show 8=2^3 by decide]
  simp only [←pow_mul,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith only [Nat.mul_le_mul_right k small,Nat.zero_le (m*k),Nat.zero_le m,Nat.zero_le k]

theorem wedge_powers (m k : ℕ) (small : 4*k ≤ m+3) :
    let d := 2*m+6
    let b := 4*(k+3)
    8*2^(d*(k+1))*(2^d*(2^k)^2)^b ≤ (2^(m+6))^(b*3) := by
  dsimp only
  rw [show 8=2^3 by decide]
  simp only [←pow_mul,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith only [Nat.mul_le_mul_right k small,Nat.zero_le m,Nat.zero_le k]

theorem edge_powers (m k t : ℕ) (big : (2*m+6)*(k+1)+3 ≤ t) :
    let d := 2*m+6
    8*2^(d*(k+1))*(3*(2*2^d))^t ≤ (2^(m+6))^(t*2) := by
  let d := 2*m+6
  have up : 3*(2*2^d) ≤ 2^3*2^d := by omega
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left up t)).trans
  rw [show 8=2^3 by decide]
  simp only [←pow_mul,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  dsimp [d]
  nlinarith only [big,Nat.zero_le t]

theorem tie_powers (m : ℕ) : 64*(2^(2*m+6))^3 = (2^m)^2*(2^(m+6))^4 := by
  rw [show 64=2^6 by decide]
  simp only [←pow_mul,←pow_add]
  congr 1
  ring

end Green51SparseFlatMatchings

#print axioms Green51SparseFlatMatchings.crowd_powers
#print axioms Green51SparseFlatMatchings.wedge_powers
#print axioms Green51SparseFlatMatchings.edge_powers
#print axioms Green51SparseFlatMatchings.tie_powers
