import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Comparing the number of small roots to the full uniform slice -/


namespace Green51OneHoleRoots

theorem choose_cube_lower (h k : ℕ) (hk : 0<k) (half : 2*k≤h) (cubic : 8*k^3≤h^2) :
    h^k≤(h.choose k)^3 := by
  let m := h+1-k
  have big : h≤2*m := by dsimp [m]; omega
  have cube : h*k^3≤m^3 := by
    have x := Nat.mul_le_mul_left h cubic
    have y := Nat.pow_le_pow_left big 3
    nlinarith
  have basic : m^k≤k^k*h.choose k :=
    (h.pow_sub_le_descFactorial k).trans (by rw [Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.mul_le_mul_right _ (Nat.factorial_le_pow _))
  have switch (a n : ℕ) : (a^3)^n=(a^n)^3 := by rw [←pow_mul,←pow_mul,Nat.mul_comm 3 n]
  have bound : (k^k)^3*h^k≤(k^k)^3*(h.choose k)^3 := calc
    _ = (h*k^3)^k := by rw [mul_pow,switch k k]; exact Nat.mul_comm _ _
    _ ≤ (m^3)^k := Nat.pow_le_pow_left cube _
    _ = (m^k)^3 := switch _ _
    _ ≤ (k^k*h.choose k)^3 := Nat.pow_le_pow_left basic _
    _ = _ := mul_pow _ _ _
  exact Nat.le_of_mul_le_mul_left bound (pow_pos (pow_pos hk _) _)

theorem finite_separation (h k : ℕ) (big : 16≤h) (size : 336≤k) (half : 2*k≤h) (cubic : 8*k^3≤h^2) :
    h*((k/4+5)*(2*h)^(k/4+4))≤h.choose k := by
  let r := k/4+4
  have small : k/4+5≤h := by omega
  have fourth : (2*h)^4≤h^5 := by
    rw [mul_pow,pow_succ h 4]
    calc
      2^4*h^4 ≤ h*h^4 := Nat.mul_le_mul_right _ big
      _ = _ := Nat.mul_comm _ _
  have pw : ((2*h)^r)^12≤h^(15*r) := calc
    _ = (((2*h)^4)^r)^3 := by rw [←pow_mul,←pow_mul,←pow_mul]; congr 1; omega
    _ ≤ ((h^5)^r)^3 := Nat.pow_le_pow_left (Nat.pow_le_pow_left fourth _) _
    _ = _ := by rw [←pow_mul,←pow_mul]; congr 1; omega
  have bd : (h*((k/4+5)*(2*h)^r))^12 ≤ (h^2*(2*h)^r)^12 :=
    Nat.pow_le_pow_left (by rw [←mul_assoc,pow_two]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ small)) _
  have all := calc
    (h*((k/4+5)*(2*h)^r))^12 ≤ (h^2*(2*h)^r)^12 := bd
    _ = h^24*((2*h)^r)^12 := by rw [mul_pow,←pow_mul]
    _ ≤ h^24*h^(15*r) := Nat.mul_le_mul_left _ pw
    _ = h^(24+15*r) := (pow_add _ _ _).symm
    _ ≤ h^(4*k) := Nat.pow_le_pow_right (by omega) (by dsimp [r]; omega)
    _ = (h^k)^4 := by rw [←pow_mul,Nat.mul_comm]
    _ ≤ ((h.choose k)^3)^4 := Nat.pow_le_pow_left (choose_cube_lower h k (by omega) half cubic) _
    _ = (h.choose k)^12 := by rw [←pow_mul]
  by_contra! opp
  exact (Nat.not_lt_of_ge all) (Nat.pow_lt_pow_left opp (by decide : (12:ℕ)≠0))

end Green51OneHoleRoots

#print axioms Green51OneHoleRoots.choose_cube_lower
#print axioms Green51OneHoleRoots.finite_separation
