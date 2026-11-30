import Green53SublinearRadiusBudgets
import Green53WideRadiusGeometry

/-! # Simultaneous codimension bounds in a linear radius window -/

open scoped Pointwise

open Finset Filter Topology Green53BasisHoles Green53ExactMedianCaps Green53MedianAffineBlocking
  Green53MedianQuotientThreshold Green53ThreeZeroHammingWindow Green53GrowingRadiusCodimension Green53SectionMaskCodimension
namespace Green53SyndromeRelationSampling
open scoped Classical

theorem word_exception {K n h s : ℕ} (hk : 0<K) (hh : 16≤h) (hs : (h+1)^2≤ s)
    (schedule : relation_scale K h*s≤n) :
    fail_share K n (fun b => word_coverage b (quotient_target K h s-1) s)≤(1/2:ℝ)^n := by
  obtain ⟨_,_,rate,head,coordinates,cost,space⟩ := admit_relations hk hh hs schedule
  have small : 1≤ s := (show 0<(h+1)^2 by positivity).trans_le hs
  exact binary_budget small (Nat.zero_lt_succ _) rate (small_ball_bits (by omega : 0<h)) head coordinates cost space

def all_relations {K n : ℕ} (h : ℕ) (b : Fin K→Frame n) : Prop :=
  ∀ s,(h+1)^2≤ s → relation_scale K h*s≤n → word_coverage b (quotient_target K h s-1) s

theorem relations_exception {K h : ℕ} (hk : 0<K) (hh : 16≤h) (n : ℕ) :
    fail_share K n (all_relations h)≤((n:ℝ)+1)*(1/2:ℝ)^n := by
  classical
  let U := (range (n+1)).filter fun s => (h+1)^2≤ s ∧ relation_scale K h*s≤n
  let Q (s : ℕ) (b : Fin K→Frame n) := ¬word_coverage b (quotient_target K h s-1) s
  rw [failure_mass]
  have sub := mass_cover U (fun b : Fin K→Frame n => ¬all_relations h b) Q (by
    intro b no
    unfold all_relations at no; push_neg at no
    obtain ⟨s,hs,sch,bad⟩ := no
    have len := (admit_relations hk hh hs sch).1.trans (Nat.div_le_self ..)
    exact ⟨s,mem_filter.mpr ⟨mem_range.mpr (by omega),hs,sch⟩,bad⟩)
  have one (s) (hs : s∈U) : mass (Q s)≤(1/2:ℝ)^n := by
    obtain ⟨enough,sch⟩ := (mem_filter.mp hs).2
    exact (failure_mass ..).symm.le.trans (word_exception hk hh enough sch)
  apply (sub.trans (sum_le_sum one)).trans
  simp only [sum_const,nsmul_eq_mul]
  have count : U.card≤n+1 := (card_filter_le ..).trans_eq (card_range _)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity)

end Green53SyndromeRelationSampling

#print axioms Green53SyndromeRelationSampling.word_exception
#print axioms Green53SyndromeRelationSampling.all_relations
#print axioms Green53SyndromeRelationSampling.relations_exception
