import MinModulusCriticalMoments
import Mathlib.Data.Nat.Choose.Sum

/-! Alternating factorial-moment bounds for the probability of an exact collision count. -/

set_option pp.fullNames true

namespace Arxiv.«2607.08366».CriticalProfiles

open Finset

theorem falling_split (a t j : ℕ) :
    a.descFactorial (t+j) = a.descFactorial t * (a-t).descFactorial j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ, Nat.descFactorial_succ, ih, Nat.descFactorial_succ (a-t)]
    rw [Nat.sub_sub]
    ring

noncomputable def coefficient (t j : ℕ) : ℝ := (-1:ℝ)^j / (t.factorial * (j.factorial:ℝ))

noncomputable def truncation (t L a : ℕ) : ℝ :=
  ∑ j ∈ range (L+1), coefficient t j * (a.descFactorial (t+j):ℝ)

theorem truncation_formula (t L a : ℕ) :
    truncation t L a = (a.choose t:ℝ) *
      ∑ j ∈ range (L+1), (-1:ℝ)^j * ((a-t).choose j : ℝ) := by
  unfold truncation
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [falling_split, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose]
  unfold coefficient
  push_cast
  field_simp

theorem truncated_point_bounds (t a m : ℕ) :
    truncation t (2*m+1) a ≤ (if a=t then (1:ℝ) else 0) ∧
      (if a=t then (1:ℝ) else 0) ≤ truncation t (2*m) a := by
  rw [truncation_formula,truncation_formula]
  rcases lt_trichotomy a t with h | rfl | h
  · simp [Nat.choose_eq_zero_of_lt h, h.ne]
  · simp [show ∀ j : ℕ, Nat.choose 0 j = if j=0 then 1 else 0 by
      intro j; cases j <;> simp]
  · let b := a-t-1
    have difference : a-t=b+1 := by dsimp [b]; omega
    have alt (L : ℕ) : ∑ j ∈ range (L+1), (-1:ℝ)^j * ((a-t).choose j : ℝ) =
        (-1:ℝ)^L*(b.choose L:ℝ) := by
      rw [difference]
      exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n:=b) (m:=L))
    simp only [if_neg h.ne',alt,pow_succ,pow_mul]
    norm_num
    constructor <;> positivity

#print axioms Arxiv.«2607.08366».CriticalProfiles.falling_split
#print axioms Arxiv.«2607.08366».CriticalProfiles.truncation_formula
#print axioms Arxiv.«2607.08366».CriticalProfiles.truncated_point_bounds

end Arxiv.«2607.08366».CriticalProfiles
