import Mathlib

/-! Coefficient comparison for identities between finite sums of geometric sequences. -/
namespace Arxiv.«2211.10788».HosoyaRecurrenceProducts
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

private theorem independent_powers (s : Finset K) (c : K → K)
    (h : ∀ n : ℕ, ∑ x ∈ s, c x * x^n = 0) : ∀ x ∈ s, c x = 0 := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha] at h
    have elim (n : ℕ) : ∑ x ∈ s, (c x*(x-a))*x^n = 0 := by
      calc
        _ = ∑ x ∈ s, (c x*x^(n+1) - a*(c x*x^n)) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [pow_succ]
          ring
        _ = 0 := by
          rw [Finset.sum_sub_distrib, ←Finset.mul_sum]
          linear_combination h (n+1) - a*h n
    have rest (x : K) (hx : x∈s) : c x=0 :=
      (mul_eq_zero.mp (ih _ elim x hx)).resolve_right
        (sub_ne_zero.mpr (fun e => ha (e ▸ hx)))
    intro x hx
    obtain rfl | hx := Finset.mem_insert.mp hx
    · simpa [Finset.sum_eq_zero fun y hy => rest y hy] using h 0
    · exact rest x hx

/-- Geometric moments determine a finite collection of coefficients, including the coefficient at zero. -/
theorem moments_injective : Function.Injective
    (fun w : K →₀ K => fun n : ℕ => w.sum fun x v => v*x^n) := by
  classical
  intro a b eq
  let s := a.support ∪ b.support
  have rep (f : K →₀ K) (hf : f.support⊆s) (n : ℕ) :
      f.sum (fun x v => v*x^n) = ∑ x ∈ s, f x*x^n := by
    apply Finset.sum_subset hf
    intro x _ hx
    simp [Finsupp.notMem_support_iff.mp hx]
  have h (n : ℕ) : ∑ x ∈ s, (a x-b x)*x^n = 0 := by
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, ←rep a Finset.subset_union_left, ←rep b Finset.subset_union_right]
    exact sub_eq_zero.mpr (congrFun eq n)
  ext x
  by_cases hx : x∈s
  · exact sub_eq_zero.mp (independent_powers s _ h x hx)
  · have h' : x∉a.support ∧ x∉b.support := by simpa [s] using hx
    simp [Finsupp.notMem_support_iff.mp h'.1,Finsupp.notMem_support_iff.mp h'.2]

#print axioms moments_injective
end
end Arxiv.«2211.10788».HosoyaRecurrenceProducts
