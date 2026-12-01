import HosoyaPrimeRowDigitSteps
import NeighboringLucasFibonacciPrimes

/-! Exact Zeckendorf index patterns for the two prime-value questions. -/
namespace Arxiv.«2211.10788».DeterminantRows
open Nat

theorem upper_digit_value (b : ℕ) : lucasFibonacciSum (b+2)=fib (b+5)+fib b := by
  rw [←third_column,show b+2=2+b by omega]
  exact half_two b

theorem lower_digit_value (b : ℕ) : lowerNeighborAtAddTwo (b+2)=fib (b+5)+fib (b+3)+fib b := by
  unfold lowerNeighborAtAddTwo
  have f2:=fib_add_two (n:=b)
  have f3:=fib_add_two (n:=b+1)
  have f4:=fib_add_two (n:=b+2)
  have f5:=fib_add_two (n:=b+3)
  simp only [Nat.add_assoc,Nat.reduceAdd] at *
  omega

theorem upper_digit_pattern {b : ℕ} (hb : 2 ≤ b) :
    (lucasFibonacciSum (b+2)).zeckendorf=[b+5,b] := by
  rw [upper_digit_value,two_digits hb (by omega)]

theorem lower_digit_pattern {b : ℕ} (hb : 2 ≤ b) :
    (lowerNeighborAtAddTwo (b+2)).zeckendorf=[b+5,b+3,b] := by
  rw [lower_digit_value,Nat.add_assoc,prefix_digit (by omega),two_digits hb (by omega)]
  have h:=fib_add_two (n:=b+2)
  have l:=fib_strictMonoOn hb (by show 2 ≤ b+2;omega) (by show b<b+2;omega)
  simp only [Nat.add_assoc,Nat.reduceAdd] at h
  rw [show b+5-1=b+4 by omega]
  omega

def upperWord (p : ℕ) := ∃ b : ℕ,2 ≤ b ∧ p.zeckendorf=[b+5,b]
def lowerWord (p : ℕ) := ∃ b : ℕ,2 ≤ b ∧ p.zeckendorf=[b+5,b+3,b]

theorem upper_values_iff_digits {p : ℕ} (hp : 100 ≤ p) :
    (∃ n,p=lucasFibonacciSum n) ↔ upperWord p := by
  constructor
  · rintro ⟨n,rfl⟩
    have hn : 4 ≤ n := by by_contra! small;interval_cases n <;> norm_num [lucasFibonacciSum,Nat.fib] at hp
    refine ⟨n-2,by omega,?_⟩
    rw [←upper_digit_pattern (by omega : 2 ≤ n-2),show n-2+2=n by omega]
  · rintro ⟨b,hb,w⟩
    refine ⟨b+2,?_⟩
    have h:=congrArg (fun l : List ℕ=>(l.map fib).sum) w
    simpa [upper_digit_value] using h

theorem lower_values_iff_digits {p : ℕ} (hp : 100 ≤ p) :
    (∃ n,p=lowerNeighborAtAddTwo n) ↔ lowerWord p := by
  constructor
  · rintro ⟨n,rfl⟩
    have hn : 4 ≤ n := by by_contra! small;interval_cases n <;> norm_num [lowerNeighborAtAddTwo,Nat.fib] at hp
    refine ⟨n-2,by omega,?_⟩
    rw [←lower_digit_pattern (by omega : 2 ≤ n-2),show n-2+2=n by omega]
  · rintro ⟨b,hb,w⟩
    refine ⟨b+2,?_⟩
    have h:=congrArg (fun l : List ℕ=>(l.map fib).sum) w
    simpa [lower_digit_value,Nat.add_assoc] using h

#print axioms upper_values_iff_digits
#print axioms lower_values_iff_digits
end Arxiv.«2211.10788».DeterminantRows
