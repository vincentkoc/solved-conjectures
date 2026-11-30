import Mathlib

/-!
# Discrete convex tests from sums of excesses

A function with nonnegative second differences on an integer interval is a sum of a constant,
a linear function and the positive parts above each level.
-/

open Finset

namespace Green39DiscreteConvexTests

private theorem first_sum (g w : ℕ → ℕ) (d : ∀ n, g (n+1)=g n+w n) (n : ℕ) :
    g n = g 0 + ∑ i ∈ range n, w i := by
  induction n with
  | zero => simp
  | succ n ih => rw [d n, ih, sum_range_succ, Nat.add_assoc]

private theorem expand (f g w : ℕ → ℕ) (dx : ∀ n, f (n+1)=f n+g n)
    (dd : ∀ n, g (n+1)=g n+w n) (m x : ℕ) (bound : x ≤ m) :
    f x = f 0 + x*g 0 + ∑ i ∈ range m, w i * (x-(i+1)) := by
  induction x with
  | zero => simp
  | succ x ih =>
    have xm : x ≤ m := by omega
    have step (i : ℕ) : x+1-(i+1) = x-(i+1) + (if i<x then 1 else 0) := by
      split <;> omega
    have cut : (range m).filter (fun i => i<x) = range x := by
      ext i; simp; omega
    rw [dx x, ih xm, first_sum g w dd x]
    simp only [step, Nat.mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib, sum_ite,
      sum_const_zero, add_zero, cut, Nat.succ_mul]
    omega

private theorem form {K : Type*} [Fintype K] (f g w : ℕ → ℕ) (dx : ∀ n, f (n+1)=f n+g n)
    (dd : ∀ n, g (n+1)=g n+w n) (m : ℕ) (v : K → ℕ) (h : ∀ i, v i ≤ m) :
      (∑ i, f (v i)) = Fintype.card K*f 0 + (∑ i, v i)*g 0 +
        ∑ t ∈ range m, w t * ∑ i, (v i-(t+1)) := by
    calc
      _ = ∑ i, (f 0 + v i*g 0 + ∑ t ∈ range m, w t*(v i-(t+1))) :=
        sum_congr rfl fun i _ => expand f g w dx dd m _ (h i)
      _ = _ := by
        simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← sum_mul]
        rw [sum_comm (s := univ) (t := range m)]
        simp_rw [mul_sum]

theorem compare {I J : Type*} [Fintype I] [Fintype J] (a : I → ℕ) (b : J → ℕ)
    (m : ℕ) (ha : ∀ i, a i ≤ m) (hb : ∀ j, b j ≤ m) (hc : Fintype.card I=Fintype.card J)
    (tails : ∀ t, (∑ i, (a i-t)) ≤ ∑ j, (b j-t))
    (f g w : ℕ → ℕ) (dx : ∀ n, f (n+1)=f n+g n) (dd : ∀ n, g (n+1)=g n+w n) :
    (∑ i, f (a i)) ≤ ∑ j, f (b j) := by
  classical
  rw [form f g w dx dd m a ha, form f g w dx dd m b hb, hc]
  exact Nat.add_le_add (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (by simpa using tails 0)) _)
    (sum_le_sum fun t _ => Nat.mul_le_mul_left _ (tails (t+1)))

/-- Binomial coefficients give the convex tests needed for a uniform fixed-size sample. -/
theorem choose_compare {I J : Type*} [Fintype I] [Fintype J] (a : I → ℕ) (b : J → ℕ)
    (m : ℕ) (ha : ∀ i, a i ≤ m) (hb : ∀ j, b j ≤ m) (hc : Fintype.card I=Fintype.card J)
    (tails : ∀ t, (∑ i, (a i-t)) ≤ ∑ j, (b j-t)) (u k : ℕ) :
    (∑ i, (u+a i).choose k) ≤ ∑ j, (u+b j).choose k := by
  cases k with
  | zero => simp [hc]
  | succ k =>
    cases k with
    | zero =>
      simpa [sum_add_distrib, hc] using
        (Nat.add_le_add_left (by simpa using tails 0 : (∑ i, a i) ≤ ∑ j, b j) (Fintype.card J*u))
    | succ k =>
      apply compare a b m ha hb hc tails (fun n => (u+n).choose (k+2))
        (fun n => (u+n).choose (k+1)) (fun n => (u+n).choose k)
      · intro n; rw [← Nat.add_assoc, Nat.choose_succ_succ]; exact Nat.add_comm ..
      · intro n; rw [← Nat.add_assoc, Nat.choose_succ_succ]; exact Nat.add_comm ..

#print axioms choose_compare

end Green39DiscreteConvexTests
