import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! Cut a prescribed integer interval into dyadic denominator intervals. -/
namespace Arxiv.«2501.03234».ThetaNumeratorColumnTiling
open Finset

private theorem from_zero {A : Type*} [AddCommMonoid A] (f : ℕ → A) (h₀ : f 0=0) (n t : ℕ) :
    ∑ i∈range t,∑ j∈Ico (2^i) (min n (2^(i+1))),f j =
    ∑ j∈range (min n (2^t)),f j := by
  induction t with
  | zero => cases n <;> simp [h₀]
  | succ t ih =>
    rw [sum_range_succ,ih]
    have le : (2:ℕ)^t ≤ 2^(t+1) := Nat.pow_le_pow_right (by decide) (by omega)
    by_cases h : 2^t≤n
    · rw [min_eq_right h]
      exact sum_range_add_sum_Ico _ (le_min h le)
    · have hn : n≤2^t := by omega
      rw [min_eq_left hn,min_eq_left (hn.trans le),Ico_eq_empty_of_le hn,sum_empty,add_zero]

theorem window {A : Type*} [AddCommMonoid A] (f : ℕ → A) {lo N t : ℕ} (hl : 0<lo) (ht : N≤2^t) :
    ∑ j∈Ico lo N,f j =
    ∑ i∈range t,∑ j∈Ico (max lo (2^i)) (min N (2^(i+1))),f j := by
  let g := fun j => if lo≤j then f j else 0
  have h := from_zero g (by simp [g,show ¬lo≤0 by omega]) N t
  rw [min_eq_left ht] at h
  have hN : (range N).filter (fun j => lo≤j)=Ico lo N := by ext j;simp;omega
  have hI (i : ℕ) : (Ico (2^i) (min N (2^(i+1)))).filter (fun j => lo≤j)=
      Ico (max lo (2^i)) (min N (2^(i+1))) := by ext j;simp;omega
  change (∑ i∈range t,∑ j∈Ico (2^i) (min N (2^(i+1))),if lo≤j then f j else 0)=
    ∑ j∈range N,if lo≤j then f j else 0 at h
  simp_rw [←sum_filter,hI] at h
  rw [hN] at h
  exact h.symm

#print axioms window
end Arxiv.«2501.03234».ThetaNumeratorColumnTiling
