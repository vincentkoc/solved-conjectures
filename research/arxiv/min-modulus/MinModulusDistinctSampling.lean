import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-! # The cost of sampling distinct residues -/

namespace Arxiv.«2607.08366».RandomValidity

theorem distinct_sample_loss {p n : ℕ} (hn : n ≤ p) :
    2*(p:ℝ)*((p:ℝ)^n-(p.descFactorial n:ℝ)) ≤ (n:ℝ)*(n-1:ℝ)*(p:ℝ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hle : n ≤ p := by omega
    have main := mul_le_mul_of_nonneg_left (ih hle) (Nat.cast_nonneg (α:=ℝ) p)
    have bound : (p.descFactorial n:ℝ) ≤ (p:ℝ)^n := by exact_mod_cast p.descFactorial_le_pow n
    have cross := mul_le_mul_of_nonneg_left bound (show 0 ≤ 2*(p:ℝ)*n by positivity)
    rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub hle,Nat.cast_succ,pow_succ]
    nlinarith only [main,cross]

theorem label_normalizer {n p : ℕ} (hp : 0<p) (hn : n ≤ p) (hs : n^2 ≤ p) :
    (p:ℝ)^n ≤ 2*((n.factorial:ℝ)*(p.choose n:ℝ)) := by
  have h := distinct_sample_loss hn
  have hsq : (n:ℝ)^2 ≤ p := by exact_mod_cast hs
  have le : (n:ℝ)*(n-1:ℝ) ≤ p := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have rhs := mul_le_mul_of_nonneg_right le (pow_nonneg (Nat.cast_nonneg (α:=ℝ) p) n)
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul] at h
  apply le_of_mul_le_mul_left (a:=(p:ℝ)) _ (by exact_mod_cast hp)
  linarith only [h,rhs]

end Arxiv.«2607.08366».RandomValidity

#print axioms Arxiv.«2607.08366».RandomValidity.distinct_sample_loss
#print axioms Arxiv.«2607.08366».RandomValidity.label_normalizer
