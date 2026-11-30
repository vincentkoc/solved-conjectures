import GoormaghtighHalfBinomial
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! # Convolution of the square-root coefficients -/

namespace Goormaghtigh.OddLength
open Finset

private def total (n : ℕ) : ℚ :=
  ∑ p ∈ antidiagonal n, coeff p.1 * coeff p.2

/-- The coefficients of the square of the full series are all one. -/
theorem convolution (n : ℕ) : (∑ p ∈ antidiagonal n, coeff p.1 * coeff p.2)=1 := by
  change total n=1
  induction n with
  | zero => norm_num [total,coeff]
  | succ n ih =>
    let a (p : ℕ × ℕ) : ℚ := (p.1:ℚ)*coeff p.1*coeff p.2
    let b (p : ℕ × ℕ) : ℚ := (p.2:ℚ)*coeff p.1*coeff p.2
    have h (m : ℕ) (p : ℕ × ℕ) (hp : p ∈ antidiagonal m) : (p.1:ℚ)+p.2=m := by
      exact_mod_cast (show p.1+p.2=m by simpa using hp)
    have sep : ((n:ℚ)+1)*total (n+1) =
        ∑ p ∈ antidiagonal (n+1), a p + ∑ p ∈ antidiagonal (n+1), b p := by
      rw [total,Finset.mul_sum,← Finset.sum_add_distrib]
      apply sum_congr rfl
      intro p hp
      have hv := h _ p hp
      push_cast at hv
      dsimp [a,b]; linear_combination (coeff p.1*coeff p.2)*hv.symm
    have sh := Finset.Nat.sum_antidiagonal_succ (f:=a) (n:=n)
    have th := Finset.Nat.sum_antidiagonal_succ' (f:=b) (n:=n)
    rw [sh,th] at sep
    have za : a (0,n+1)=0 := by simp [a]
    have zb : b (n+1,0)=0 := by simp [b]
    rw [za,zb,zero_add,zero_add,← Finset.sum_add_distrib] at sep
    have step : ((n:ℚ)+1)*total (n+1)=((n:ℚ)+1)*total n := by
      rw [sep,total,Finset.mul_sum]
      apply sum_congr rfl
      intro p hp
      dsimp [a,b];push_cast
      linear_combination (coeff p.2/2)*coeff_step p.1 + (coeff p.1/2)*coeff_step p.2 +
        (coeff p.1*coeff p.2)*(h n p hp)
    exact (mul_left_cancel₀ (by positivity) step).trans ih

end Goormaghtigh.OddLength

#print axioms Goormaghtigh.OddLength.convolution
