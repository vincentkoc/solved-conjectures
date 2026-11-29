import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Point-probability bounds from alternating binomial sums -/


namespace Green51PoissonRows
open Finset

def partialSum (n s : ℕ) : ℝ := ∑ j∈range (s+1),(-1:ℝ)^j*(n.choose j:ℝ)

def sieveTerm (t j : ℕ) : ℝ := (-1:ℝ)^j*((t+j).choose t:ℝ)

theorem partial_positive_row (n s : ℕ) : partialSum (n+1) s=(-1:ℝ)^s*(n.choose s:ℝ) := by
  unfold partialSum
  exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n:=n) (m:=s))

theorem partial_zero_row (s : ℕ) : partialSum 0 s=1 := by
  induction s with
  | zero => simp [partialSum]
  | succ s ih =>
    unfold partialSum at ih ⊢
    rw [sum_range_succ,ih]
    simp

theorem sieve_row (b t s : ℕ) :
    ∑ j∈range (s+1),sieveTerm t j*(b.choose (t+j):ℝ)=(b.choose t:ℝ)*partialSum (b-t) s := by
  unfold partialSum
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  have h := Nat.choose_mul (n:=b) (k:=t+j) (Nat.le_add_right t j)
  rw [Nat.add_sub_cancel_left] at h
  have hr : (b.choose (t+j):ℝ)*((t+j).choose t:ℝ)=(b.choose t:ℝ)*((b-t).choose j:ℝ) := by exact_mod_cast h
  dsimp [sieveTerm]
  calc
    _ = (-1:ℝ)^j*((b.choose (t+j):ℝ)*((t+j).choose t:ℝ)) := by ring
    _ = _ := by rw [hr]; ring

theorem row_bracket (b t s : ℕ) :
    (∑ j∈range (2*s+2),sieveTerm t j*(b.choose (t+j):ℝ)) ≤ (if b=t then (1:ℝ) else 0) ∧
    (if b=t then (1:ℝ) else 0) ≤ ∑ j∈range (2*s+1),sieveTerm t j*(b.choose (t+j):ℝ) := by
  rw [show 2*s+2=(2*s+1)+1 by omega,sieve_row,sieve_row]
  rcases lt_trichotomy b t with lt|eq|gt
  · simp [Nat.choose_eq_zero_of_lt lt,lt.ne]
  · simp [eq,partial_zero_row]
  · have rem : b-t=(b-t-1)+1 := by omega
    rw [rem,partial_positive_row,partial_positive_row,if_neg gt.ne']
    rw [pow_succ,pow_mul]
    norm_num
    constructor <;> positivity

end Green51PoissonRows

#print axioms Green51PoissonRows.partialSum
#print axioms Green51PoissonRows.sieveTerm
#print axioms Green51PoissonRows.partial_positive_row
#print axioms Green51PoissonRows.partial_zero_row
#print axioms Green51PoissonRows.sieve_row
#print axioms Green51PoissonRows.row_bracket
