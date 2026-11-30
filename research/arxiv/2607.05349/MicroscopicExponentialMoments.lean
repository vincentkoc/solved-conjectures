import Mathlib

/-! Detection of a distinguished exponential term by finitely many power moments.
The other frequencies may coincide. -/

open Finset

namespace Arxiv.«2607.05349».MomentTest

def moment {ι : Type*} (s : Finset ι) (z b : ℝ) (x a : ι → ℝ) (k : ℕ) : ℝ :=
  b*z^k + ∑ i ∈ s, a i * (x i)^k

private theorem shift {ι : Type*} (s : Finset ι) (z b y : ℝ) (x a : ι → ℝ) (k : ℕ) :
    moment s z (b*(z-y)) x (fun i => a i*(x i-y)) k =
      moment s z b x a (k+1) - y * moment s z b x a k := by
  unfold moment
  simp_rw [pow_succ]
  rw [mul_add, mul_sum]
  have term (i : ι) : a i*(x i-y)*x i^k =
      a i*(x i^k*x i) - y*(a i*x i^k) := by ring
  simp_rw [term, sum_sub_distrib]
  ring

theorem detect {ι : Type*} (s : Finset ι) (z b : ℝ) (x a : ι → ℝ)
    (hb : b ≠ 0) (separate : ∀ i ∈ s, x i ≠ z) :
    ∃ k ≤ s.card, moment s z b x a k ≠ 0 := by
  classical
  induction s using Finset.induction_on generalizing b a with
  | empty => exact ⟨0, by simp, by simpa [moment] using hb⟩
  | @insert j s hj ih =>
    by_contra! van
    have sep := separate j (mem_insert_self j s)
    obtain ⟨k, hk, nonzero⟩ := ih (b*(z-x j)) (fun i => a i*(x i-x j))
      (mul_ne_zero hb (sub_ne_zero.mpr sep.symm))
      (fun i hi => separate i (mem_insert_of_mem hi))
    have v0 := van k (by rw [card_insert_of_notMem hj]; omega)
    have v1 := van (k+1) (by rw [card_insert_of_notMem hj]; omega)
    apply nonzero
    have twice := shift (insert j s) z b (x j) x a k
    rw [v0, v1] at twice
    simpa [moment, hj] using twice

#print axioms Arxiv.«2607.05349».MomentTest.detect

end Arxiv.«2607.05349».MomentTest
