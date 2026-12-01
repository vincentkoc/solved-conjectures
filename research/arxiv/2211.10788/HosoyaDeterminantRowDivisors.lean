import FormalConjectures.Arxiv.«2211.10788».LucasFibonacciSumPrimes
import Mathlib.Tactic

/-! Fibonacci factors in the determinant Hosoya triangle.
Coordinates (a,b) give column a+1 in row a+b+1. -/
namespace Arxiv.«2211.10788».DeterminantRows

def cell (a b : ℕ) := Nat.fib a*Nat.fib (b+2)+Nat.fib (a+1)*Nat.fib b

theorem third_column (n : ℕ) : cell 2 n=lucasFibonacciSum n := by
  simp [cell,lucasFibonacciSum]
  ring

theorem cell_formula (a b : ℕ) : cell a b=Nat.fib (a+b)+2*Nat.fib a*Nat.fib b := by
  cases a with
  | zero => simp [cell]
  | succ a =>
    rw [Nat.succ_add,Nat.fib_add]
    unfold cell
    rw [Nat.fib_add_two (n:=b),show a.succ+1=a+2 from rfl,Nat.fib_add_two (n:=a)]
    ring

theorem cell_comm (a b : ℕ) : cell a b=cell b a := by
  rw [cell_formula,cell_formula,add_comm a b]
  ring

theorem cell_factor {a b q : ℕ} (row : q∣a+b+3) (column : q∣a+1 ∨ q∣a+2) :
    Nat.fib q∣cell a b := by
  have first : ∀ x y : ℕ, q∣x+y+3 → q∣x+1 → Nat.fib q∣cell x y := by
    intro x y h d
    have hy : q∣y+2 := by
      have e : x+1+(y+2)=x+y+3 := by omega
      exact (Nat.dvd_add_right d).mp (e.symm ▸ h)
    exact dvd_add (dvd_mul_of_dvd_right (Nat.fib_dvd q (y+2) hy) _) (dvd_mul_of_dvd_left (Nat.fib_dvd q (x+1) d) _)
  cases column with
  | inl h => exact first a b row h
  | inr h =>
    rw [cell_comm]
    apply first
    · simpa only [add_comm b a] using row
    · have e : a+2+(b+1)=a+b+3 := by omega
      exact (Nat.dvd_add_right h).mp (e.symm ▸ row)

theorem different_fib_primes {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) :
    (Nat.fib p).Coprime (Nat.fib q) := by
  change Nat.gcd _ _=1
  rw [←Nat.fib_gcd,(Nat.coprime_primes pp qp).mpr ne,Nat.fib_one]

#print axioms third_column
#print axioms cell_factor
#print axioms different_fib_primes
end Arxiv.«2211.10788».DeterminantRows
