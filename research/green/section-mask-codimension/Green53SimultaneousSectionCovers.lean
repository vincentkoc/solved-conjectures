import Green53LogarithmicMaskBudgets
import Green53SectionWordBlocking

/-! # Simultaneous coverage of all admitted quotient diameters -/

open scoped Pointwise

open Finset Filter Topology Green53BasisHoles Green53ExactMedianCaps Green53MedianAffineBlocking
  Green53MedianQuotientThreshold Green53ThreeZeroHammingWindow Green53GrowingRadiusCodimension
namespace Green53SectionMaskCodimension
open scoped Classical

def all_words {K n : ℕ} (b : Fin K→Frame n) : Prop :=
  ∀ s,3≤ s → section_scale K*2^((K-1)*s)≤n → word_coverage b (codimension_budget K s-1) s

theorem all_words_rate {K : ℕ} (hk : 2≤K) (n : ℕ) :
    fail_share K n all_words≤((n:ℝ)+1)*(1/2:ℝ)^(n/2) := by
  classical
  let U := (range (n+1)).filter fun s => 3≤ s ∧ section_scale K*2^((K-1)*s)≤n
  let Q (s : ℕ) (b : Fin K→Frame n) := ¬word_coverage b (codimension_budget K s-1) s
  rw [failure_mass]
  have sub := mass_cover U (fun b : Fin K→Frame n => ¬all_words b) Q (by
    intro b no
    unfold all_words at no
    push_neg at no
    obtain ⟨s,hs,sch,bad⟩ := no
    have len := (section_budget hk hs sch).1.trans (Nat.div_le_self ..)
    exact ⟨s,mem_filter.mpr ⟨mem_range.mpr (by omega),hs,sch⟩,bad⟩)
  have one (s) (hs : s∈U) : mass (Q s)≤(1/2:ℝ)^(n/2) := by
    obtain ⟨enough,schedule⟩ := (mem_filter.mp hs).2
    have pos := budget_pos (by omega : 0<K) enough
    exact (failure_mass ..).symm.le.trans (section_exceptions enough (by omega) (section_budget hk enough schedule).2.2)
  apply (sub.trans (sum_le_sum one)).trans
  simp only [sum_const,nsmul_eq_mul]
  have count : U.card≤n+1 := (card_filter_le ..).trans_eq (card_range _)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity)

end Green53SectionMaskCodimension

#print axioms Green53SectionMaskCodimension.all_words
#print axioms Green53SectionMaskCodimension.all_words_rate
