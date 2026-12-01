import HosoyaPrimeRowSquareCriterion
import Mathlib.Data.Nat.Fib.Zeckendorf

/-! Removing two columns and four rows removes the leading Fibonacci digit. -/
namespace Arxiv.«2211.10788».DeterminantRows
open Nat

def halfCell (a d : ℕ) := cell a (a+d)
def halfRow (a d : ℕ) := a+a+d+1

theorem lucas_four (n : ℕ) : traceLucas (n+4)-traceLucas n=5*(fib (n+2):ℤ) := by
  have a:=trace_three (n+1)
  have b:=trace_succ n
  unfold traceLucas at *
  simp only [Nat.add_assoc,Nat.reduceAdd] at *
  rw [show n+4+1=n+5 by omega]
  have f2:=fib_add_two (n:=n)
  have f3:=fib_add_two (n:=n+1)
  have f4:=fib_add_two (n:=n+2)
  have f5:=fib_add_two (n:=n+3)
  simp only [Nat.add_assoc,Nat.reduceAdd] at f2 f3 f4 f5
  omega

theorem half_advance (a d : ℕ) :
    halfCell (a+2) d=fib (halfRow a d+4)+halfCell a d := by
  have h:=cell_trace a d
  have h2:=cell_trace (a+2) d
  have l:=lucas_four (a+a+d+3)
  rw [show a+2+(a+2)+d+3=a+a+d+3+4 by omega,pow_add] at h2
  norm_num at h2
  unfold halfCell halfRow
  have e : a+a+d+1+4=a+a+d+3+2 := by omega
  rw [e]
  omega

theorem half_zero (d : ℕ) : halfCell 0 d=fib d := by simp [halfCell,boundary_cell]
theorem half_one (d : ℕ) : halfCell 1 d=fib (d+3)+fib (d+1) := by
  rw [halfCell,cell_formula,show 1+(1+d)=d+2 by omega,show 1+d=d+1 by omega]
  have h:=fib_add_two (n:=d+1)
  simp only [Nat.add_assoc,Nat.reduceAdd] at h
  simp only [fib_one,Nat.mul_one]
  omega

theorem half_two (d : ℕ) : halfCell 2 d=fib (d+5)+fib d := by
  simpa [halfRow,half_zero,Nat.add_assoc] using half_advance 0 d

theorem half_size (a d : ℕ) : halfCell a d < fib (halfRow a d+3) := by
  have h:=fib_add a (a+d)
  rw [halfCell,cell_formula,halfRow,show a+(a+d)=a+a+d by omega,Nat.mul_assoc]
  have h1:=fib_add_two (n:=a+a+d)
  have h2:=fib_add_two (n:=a+a+d+1)
  have h3:=fib_lt_fib_succ (show 2 ≤ a+a+d+3 by omega)
  have lo : fib a*fib (a+d) ≤ fib (a+a+d+1) := by rw [←Nat.add_assoc] at h;omega
  simp only [Nat.add_assoc,Nat.reduceAdd] at h1 h2 h3 lo ⊢
  omega

theorem prefix_digit {i p : ℕ} (hi : 2 ≤ i) (h : p < fib (i-1)) :
    (fib i+p).zeckendorf=i::p.zeckendorf := by
  have eq : greatestFib (fib i+p)=i := by
    have a:=le_greatestFib.mpr (show fib i ≤ fib i+p by omega)
    have e:=fib_add_two (n:=i-1)
    rw [show i-1+1=i by omega,show i-1+2=i+1 by omega] at e
    have b:=greatestFib_lt.mpr (show fib i+p < fib (i+1) by omega)
    omega
  rw [zeckendorf_of_pos (by have := fib_pos.mpr (by omega : 0 < i);omega),eq,Nat.add_sub_cancel_left]

theorem single_digit {i : ℕ} (hi : 2 ≤ i) : (fib i).zeckendorf=[i] := by
  simpa using prefix_digit (p:=0) hi (fib_pos.mpr (by omega))

theorem two_digits {i b : ℕ} (hb : 2 ≤ b) (gap : b+2 ≤ i) :
    (fib i+fib b).zeckendorf=[i,b] := by
  rw [prefix_digit (by omega),single_digit hb]
  exact fib_strictMonoOn hb (by change 2 ≤ i-1;omega) (by omega)

theorem advance_digits (a d : ℕ) :
    (halfCell (a+2) d).zeckendorf=(halfRow a d+4)::(halfCell a d).zeckendorf := by
  rw [half_advance,prefix_digit (by omega)]
  exact half_size a d

#print axioms advance_digits
end Arxiv.«2211.10788».DeterminantRows
