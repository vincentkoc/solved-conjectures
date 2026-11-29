import Erdos478FiniteAnchorQuotients

/-! # An elementary square-sum bound for odd common divisors -/
namespace Erdos478.AnchorQuotients
open Finset
noncomputable section

private theorem odd_term {x : ℝ} (hx : 0<x) :
    1/(2*x+1)^2≤1/(4*x)-1/(4*(x+1)) := by
  calc _≤1/(4*x*(x+1)) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
       _=_ := by field_simp;ring

theorem odd_square_sum (n : ℕ) : ∑ j∈range n,1/(2*(j:ℝ)+3)^2≤17/72 := by
  have tail (k : ℕ) : (∑ j∈range k,1/(2*(j:ℝ)+5)^2)+1/(4*((k:ℝ)+2))≤1/8 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      have term := odd_term (show 0<(k:ℝ)+2 by positivity)
      rw [show 2*((k:ℝ)+2)+1=2*k+5 by ring,show (k:ℝ)+2+1=k+3 by ring] at term
      rw [sum_range_succ,Nat.cast_succ,show (k:ℝ)+1+2=k+3 by ring]
      linarith only [term,ih]
  cases n with
  | zero => norm_num
  | succ n =>
    rw [sum_range_succ']
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,mul_zero,zero_add]
    have eq (j : ℕ) : 2*((j:ℝ)+1)+3=2*j+5 := by ring
    simp_rw [eq]
    have pos : 0≤1/(4*((n:ℝ)+2)) := by positivity
    linarith only [tail n,pos]

#print axioms odd_square_sum
end
end Erdos478.AnchorQuotients
