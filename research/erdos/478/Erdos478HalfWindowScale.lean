import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-! A double-exponential deletion diameter and the count cost of excluding small primes. -/
namespace Erdos478.RobustHalves

def tower (a : ℕ) : ℕ := 2 ^ (2 ^ a : ℕ)

theorem tower_mono : Monotone tower := fun _ _ h =>
  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h)

theorem tower_succ (a : ℕ) : tower (a+1) = tower a ^ 2 := by
  simp only [tower,pow_succ (2 : ℕ) a,pow_mul]

theorem tower_size_bound {n b : ℕ} (nb : n ≤ b) (big : 4 ≤ b) :
    (tower b + 2*(2*n) + 2)^((2*n)*(2*n)) ≤ tower (4*b) := by
  let B := 2^b
  let H := tower b
  have small : n ≤ B := nb.trans (Nat.lt_two_pow_self.le)
  have bh : B ≤ H := Nat.lt_two_pow_self.le
  have three : 3 ≤ H := (show 3 ≤ tower 4 by decide).trans (tower_mono big)
  have base : H + 2*(2*n) + 2 ≤ H^4 := by
    nlinarith only [small.trans bh,three,sq_nonneg (H-3:ℤ),Nat.le_mul_self (H^2)]
  have scal : 4*((2*n)*(2*n)) ≤ 16*B^2 := by
    have := Nat.mul_le_mul small small
    nlinarith only [this]
  have e : B*(4*((2*n)*(2*n))) ≤ 2^(4*b) := calc
    _ ≤ B*(16*B^2) := Nat.mul_le_mul_left B scal
    _ = 2^(3*b+4) := by dsimp [B];rw [show 3*b+4 = b*3+4 by omega,pow_add,pow_mul];ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ (H^4)^((2*n)*(2*n)) := Nat.pow_le_pow_left base _
    _ = 2^(B*(4*((2*n)*(2*n)))) := by simp only [H,tower,B,pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) e

theorem count_room {b q : ℕ} (big : 4 ≤ b) (qb : 8*b ≤ q) :
    tower (4*b) + 1 + tower b ≤ tower q := by
  have self : tower b ≤ tower (4*b) := tower_mono (by omega)
  have hi : 3 ≤ tower (4*b) := (show 3 ≤ tower 1 by decide).trans (tower_mono (by omega))
  have room : tower (4*b) + 1 + tower b ≤ tower (4*b)^2 := by nlinarith
  exact room.trans ((tower_succ (4*b)) ▸ (tower_mono (show 4*b+1 ≤ q by omega)))

#print axioms tower
#print axioms tower_mono
#print axioms tower_succ
#print axioms tower_size_bound
#print axioms count_room
end Erdos478.RobustHalves
