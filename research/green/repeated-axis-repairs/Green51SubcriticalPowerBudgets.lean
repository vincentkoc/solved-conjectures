import Mathlib.Tactic

/-! # A finite coefficient for each fixed sub-square-root exponent -/

open scoped Pointwise

namespace Green51RepeatedAxes

theorem power_budget {d u q k : ℕ} (kpos : 0 < k) (inflate : u ≤ 2*d)
    (sparse : d^k ≤ q^(k-1)) (scale : (24*k)^(3*k) < q) :
    (4*(3*k)*u)^(3*k) * q^2 < q^(3*k) := by
  have h : 4*(3*k)*u ≤ (24*k)*d :=
    (Nat.mul_le_mul_left _ inflate).trans_eq (by ring)
  have dp : d^(3*k) ≤ q^(3*(k-1)) := by
    rw [Nat.mul_comm 3 k,pow_mul,Nat.mul_comm 3 (k-1),pow_mul]
    exact Nat.pow_le_pow_left sparse 3
  have qp : 0 < q := lt_of_le_of_lt (Nat.zero_le _) scale
  calc _ ≤ ((24*k)*d)^(3*k)*q^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)
       _ = ((24*k)^(3*k)*d^(3*k))*q^2 := by rw [mul_pow]
       _ ≤ ((24*k)^(3*k)*q^(3*(k-1)))*q^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ dp)
       _ < (q*q^(3*(k-1)))*q^2 := Nat.mul_lt_mul_of_pos_right
          (Nat.mul_lt_mul_of_pos_right scale (pow_pos qp _)) (pow_pos qp _)
       _ = q^(3*k) := by
         rw [←pow_succ',←pow_add]
         congr 1
         omega

end Green51RepeatedAxes

#print axioms Green51RepeatedAxes.power_budget
