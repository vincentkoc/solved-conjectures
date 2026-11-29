import Green51LogDensityWindow

/-! # A finite allowance for twice the base-two logarithm -/

open Finset
namespace Green51CircuitContraction

/-- An explicit rank allowance with a cubic logarithmic loss in the pair-counting bound. -/
def width (n : ℕ) := 2 * Nat.log 2 n - 3 * (Nat.log 2 (Nat.log 2 n + 2) + 5)

private theorem floor_room {k : ℕ} (large : 4 ≤ k) : 4 * k ≤ 2^k := by
  induction k, large using Nat.le_induction with
  | base => decide
  | succ n h ih => rw [pow_succ]; omega

private theorem cross_pairs (a : ℕ) : a^2 ≤ (2 * a).choose 2 := by
  cases a with
  | zero => decide
  | succ a =>
    rw [Nat.choose_two_right, show 2 * (a + 1) - 1 = 2 * a + 1 by omega]
    have h : 2 * (a + 1)^2 ≤ 2 * (a + 1) * (2 * a + 1) := by nlinarith
    omega

/-- The explicit width satisfies the pair-counting condition in every dimension at least sixteen. -/
theorem width_room {n : ℕ} (hn : 16 ≤ n) :
    let e := width n
    2^e * (4 * (e + 1)) * (e + 1).choose 2 < (2 * ((n - e - 1) / 2 + 1)).choose 2 := by
  let k := Nat.log 2 n
  let j := Nat.log 2 (k + 2)
  let e := width n
  let s := (n - e - 1) / 2
  change 2^e * (4 * (e + 1)) * (e + 1).choose 2 < (2 * (s + 1)).choose 2
  have large : 4 ≤ k := Nat.le_log_of_pow_le (by decide) (by simpa using hn)
  have kn : 2^k ≤ n := Nat.pow_log_le_self 2 (by omega)
  have ek : e ≤ 2 * k := Nat.sub_le ..
  have kn₀ := floor_room large
  have fact : 2^k = 4 * 2^(k - 2) := by
    calc
      _ = 2^(2 + (k - 2)) := by congr 1; omega
      _ = _ := by rw [pow_add]; rfl
  have enough : 2^(k - 2) ≤ s + 1 := by dsimp [s]; omega
  have lower := (cross_pairs (2^(k - 2))).trans (Nat.choose_le_choose 2 (Nat.mul_le_mul_left 2 enough))
  by_cases ep : e = 0
  · rw [ep]; simp only [pow_zero, zero_add, Nat.choose_eq_zero_of_lt (by decide : 1 < 2), mul_zero]
    exact lt_of_lt_of_le (by positivity) lower
  have allowed : 3 * (j + 5) ≤ 2 * k := by
    by_contra! neg
    exact ep (by change (2 * k - 3 * (j + 5)) = 0; omega)
  have total : e + 3 * (j + 5) = 2 * k := by change (2 * k - 3 * (j + 5)) + 3 * (j + 5) = 2 * k; omega
  have kp : k + 2 < 2^(j + 1) := Nat.lt_pow_succ_log_self (by decide) (k + 2)
  have small : e + 1 ≤ 2^(j + 2) := by rw [show j + 2 = (j + 1) + 1 by omega, pow_succ]; omega
  have cp : (e + 1).choose 2 ≤ (e + 1)^2 := by
    rw [Nat.choose_two_right, pow_two]
    exact (Nat.div_le_self ..).trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))
  calc
    _ ≤ 2^e * (4 * 2^(j + 2)) * (2^(j + 2))^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4 small)) (cp.trans (Nat.pow_le_pow_left small 2))
    _ = 2^(e + 2 + 3 * (j + 2)) := by rw [show (4:ℕ) = 2^2 by decide, ←pow_mul, ←pow_add, ←pow_add, ←pow_add]; congr 1; omega
    _ < (2^(k - 2))^2 := by rw [←pow_mul]; apply Nat.pow_lt_pow_right (by decide); omega
    _ ≤ _ := lower

/-- The dimension remaining after the rank allowance is positive. -/
theorem width_lt {n : ℕ} (hn : 16 ≤ n) : width n < n := by
  let k := Nat.log 2 n
  have large : 4 ≤ k := Nat.le_log_of_pow_le (by decide) (by simpa using hn)
  have le := (floor_room large).trans (Nat.pow_log_le_self 2 (by omega : n ≠ 0))
  have bound : width n ≤ 2 * k := Nat.sub_le ..
  omega

end Green51CircuitContraction
#print axioms Green51CircuitContraction.width_room
#print axioms Green51CircuitContraction.width
#print axioms Green51CircuitContraction.width_lt
