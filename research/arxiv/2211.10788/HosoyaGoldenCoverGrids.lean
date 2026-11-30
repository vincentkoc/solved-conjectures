import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic

/-! A convergent at the scale of each modulus provides a covering grid for the golden rotation. -/
namespace Arxiv.«2211.10788».PrimeRotation
open Real

private theorem fib_le_power (n : ℕ) : (Nat.fib n:ℝ) ≤ goldenRatio^n := by
  cases n with
  | zero => norm_num
  | succ n =>
    have id := goldenRatio_mul_fib_succ_add_fib n
    have grow := mul_le_mul_of_nonneg_right one_lt_goldenRatio.le (Nat.cast_nonneg (Nat.fib (n+1)) : (0:ℝ)≤_)
    linarith only [id,grow,Nat.cast_nonneg (α:=ℝ) (Nat.fib n)]

theorem fibonacci_grid (M : ℕ) (mp : 0<M) :
    ∃ q p : ℕ, 4*M≤q ∧ q≤8*M ∧ q.Coprime p ∧ |goldenRatio*q-p| * q≤1 := by
  have ex : ∃ n : ℕ, 4*M≤Nat.fib n := by
    refine ⟨4*M+5,?_⟩
    exact (show 4*M≤4*M+5 by omega).trans (Nat.le_fib_self (by omega))
  let n := Nat.find ex
  have hi : 4*M≤Nat.fib n := Nat.find_spec ex
  have ge : 2≤n := by
    by_contra! bad
    have cases : n=0 ∨ n=1 := by omega
    rcases cases with h|h <;> rw [h] at hi <;> norm_num at hi <;> omega
  obtain ⟨j,eq⟩ : ∃ j : ℕ,n=j+2 := ⟨n-2,by omega⟩
  have prev : Nat.fib (j+1)<4*M := lt_of_not_ge (Nat.find_min ex (show j+1<n by omega))
  have prev' : Nat.fib j<4*M := lt_of_not_ge (Nat.find_min ex (show j<n by omega))
  have cap : Nat.fib n ≤ 8*M := by rw [eq,Nat.fib_add_two]; omega
  refine ⟨Nat.fib n,Nat.fib (n+1),hi,cap,Nat.fib_coprime_fib_succ n,?_⟩
  rw [abs_sub_comm,fib_succ_sub_goldenRatio_mul_fib,abs_pow]
  refine (mul_le_mul_of_nonneg_left (fib_le_power n) (pow_nonneg (abs_nonneg _) _)).trans ?_
  rw [←mul_pow,abs_of_neg goldenConj_neg,neg_mul,mul_comm goldenConj goldenRatio,
    goldenRatio_mul_goldenConj,neg_neg,one_pow]

#print axioms fibonacci_grid
end Arxiv.«2211.10788».PrimeRotation
