import BuchiConicParametrization

/-! Sampling a nonzero multiple of the square map uses each frequency at most twice. -/

set_option pp.fullNames true

open Finset
namespace Buchi.ConicWindow

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

theorem square_fiber (S : Finset K) {c : K} (hc : c ≠ 0) (z : K) :
    (S.filter (fun k => c*k^2 = z)).card ≤ 2 := by
  classical
  let T := S.filter (fun k => c*k^2 = z)
  by_cases h : T.Nonempty
  · obtain ⟨u,hu⟩ := h
    have hu' : c*u^2 = z := (mem_filter.mp hu).2
    have sub : T ⊆ {u,-u} := by
      intro k hk
      have rel : c*k^2 = c*u^2 := (mem_filter.mp hk).2.trans hu'.symm
      simpa only [mem_insert,mem_singleton] using sq_eq_sq_iff_eq_or_eq_neg.mp
        (mul_left_cancel₀ hc rel)
    exact (card_le_card sub).trans card_le_two
  · have eq := not_nonempty_iff_eq_empty.mp h
    change T.card ≤ 2
    simp [eq]

theorem square_sample (S : Finset K) {c : K} (hc : c ≠ 0)
    (f : K → ℝ) (hf : ∀ k, 0 ≤ f k) :
    ∑ k ∈ S, f (c*k^2) ≤ 2 * ∑ z : K, f z := by
  classical
  rw [←sum_fiberwise' S (fun k => c*k^2) f, mul_sum]
  apply sum_le_sum
  intro z _
  simp only [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast square_fiber S hc z) (hf z)

#print axioms Buchi.ConicWindow.square_fiber
#print axioms Buchi.ConicWindow.square_sample

end Buchi.ConicWindow
