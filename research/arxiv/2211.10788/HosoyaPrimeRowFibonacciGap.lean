import HosoyaDeterminantRowDivisors

/-! Every interior entry of a row of index at least six lies in its own open Fibonacci gap. -/
namespace Arxiv.«2211.10788».DeterminantRows
open Nat

theorem product_bracket (a b : ℕ) : fib (a+b) ≤ fib (a+1)*fib (b+1) ∧
    fib (a+1)*fib (b+1) ≤ fib (a+b+1) := by
  refine ⟨?_,by rw [fib_add];omega⟩
  cases a with
  | zero => simpa using fib_mono (show b ≤ b+1 by omega)
  | succ a =>
    rw [show a+1+b=a+b+1 by omega,fib_add,show a+1+1=a+2 by omega,fib_add_two,add_mul]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (fib_mono (show b ≤ b+1 by omega))) _

theorem double_fib_gt {s : ℕ} (h : 3 ≤ s) : fib (s+1) < 2*fib s := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le h
  have lt:=fib_lt_fib_succ (show 2 ≤ k+2 by omega)
  have hh:=fib_add_two (n:=k+2)
  rw [show 3+k=k+2+1 by omega,show k+2+1+1=k+2+2 by omega]
  omega

theorem interior_gap (a b : ℕ) (h : 3 ≤ a+b) :
    fib (a+b+3) < cell (a+1) (b+1) ∧ cell (a+1) (b+1) < fib (a+b+4) := by
  obtain ⟨lo,hi⟩:=product_bracket a b
  have dl:=double_fib_gt h
  have lt:=fib_lt_fib_succ (show 2 ≤ a+b+1 by omega)
  have h3:=fib_add_two (n:=a+b+1)
  have h4:=fib_add_two (n:=a+b+2)
  rw [cell_formula,show a+1+(b+1)=a+b+2 by omega]
  rw [Nat.mul_assoc]
  simp only [Nat.add_assoc, Nat.reduceAdd] at dl lt h3 h4 lo hi ⊢
  omega

theorem boundary_cell (n : ℕ) : cell 0 n=fib n := by simp [cell_formula]

#print axioms interior_gap
end Arxiv.«2211.10788».DeterminantRows
