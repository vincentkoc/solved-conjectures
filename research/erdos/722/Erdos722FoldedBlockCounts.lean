import Erdos722FoldedLineCounts
import Erdos722RefinementBlockCounts

/-! The number of finite ordered pairs of rows containing one quartet. -/

namespace Erdos722.FoldedSystems
open Finset OnePoint
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

def quartets (K : Type*) [Fintype K] : Finset (Finset K) := univ.powersetCard 4

noncomputable def finiteLabels (B : Finset K) : Finset K := by
  classical
  exact univ.filter fun t ↦ B ∈ row (↑t : OnePoint K)

omit [CharP K 2] in
theorem mem_finiteLabels (B : Finset K) (t : K) :
    t ∈ finiteLabels B ↔ B ∈ row (↑t : OnePoint K) := by
  classical
  simp [finiteLabels]

omit [CharP K 2] in
theorem count_finiteLabels (B : Finset K) :
    (labels B).card = (finiteLabels B).card + (if B ∈ row (∞ : OnePoint K) then 1 else 0) := by
  classical
  have he : labels B = if B ∈ row (∞ : OnePoint K) then insert ∞ ((finiteLabels B).map finiteLabel)
      else (finiteLabels B).map finiteLabel := by
    ext p
    cases p with
    | infty =>
      rw [mem_labels]
      split_ifs with h
      · exact iff_of_true h (mem_insert_self _ _)
      · exact iff_of_false h (infinite_outside _)
    | coe t =>
      rw [mem_labels]
      split_ifs
      · rw [mem_insert,or_iff_right (coe_ne_infty _),mem_finiteLabel,mem_finiteLabels]
      · rw [mem_finiteLabel,mem_finiteLabels]
  rw [he]
  split_ifs
  · rw [card_insert_of_notMem (infinite_outside _),card_map]
  · rw [card_map,add_zero]

theorem pair_weight (B : Finset K) (hc : B.card = 4) :
    (finiteLabels B).card*((finiteLabels B).card-1)+2 =
      2*(labels B).card+(if B ∈ fiveFamily K then 4 else 0) := by
  have eqn := count_finiteLabels B
  by_cases ha : B ∈ row (∞ : OnePoint K)
  · rw [if_pos ha] at eqn
    by_cases hn : (finiteLabels B).Nonempty
    · obtain ⟨t,ht⟩ := hn
      have hf := ((affine_intersection B t).mp ⟨ha,(mem_finiteLabels _ _).mp ht⟩).2.1
      rw [if_pos ((mem_fiveFamily _).mpr ⟨hc,hf⟩),hf,show (finiteLabels B).card = 4 by omega]
    · have h₀ : (finiteLabels B).card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn)
      have hf : B ∉ fiveFamily K := fun h ↦ by have := ((mem_fiveFamily _).mp h).2; omega
      rw [if_neg hf,h₀,eqn,h₀]
  · rw [if_neg ha,add_zero] at eqn
    have hm : B ∉ fiveFamily K := by
      intro hh
      have hx := five_labels hc ((mem_fiveFamily _).mp hh).2
      apply ha
      rw [←mem_labels,hx]
      exact mem_insert_self _ _
    have hn : (labels B).card ≠ 5 := fun hh ↦ hm ((mem_fiveFamily B).mpr ⟨hc,hh⟩)
    rw [if_neg hm,←eqn]
    rcases one_two_five B hc with h|h|h
    · rw [h]
    · rw [h]
    · exact (hn h).elim

theorem row_size (t : OnePoint K) : (row t).card*4 = (Fintype.card K).choose 3 := by
  simpa using BlockRefinements.design_size (row_design t)

theorem five_size (h : 3 ∣ Fintype.card K - 1) : (fiveFamily K).card*6 = (Fintype.card K).choose 2 := by
  simpa only [show Nat.choose 4 2 = 6 by decide] using BlockRefinements.design_size (five_design h)

theorem five_empty (h : ¬3 ∣ Fintype.card K - 1) : fiveFamily K = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro B hB
  exact h (five_exists_iff.mp ⟨B,(mem_fiveFamily B).mp hB⟩)

#print axioms pair_weight
#print axioms row_size
#print axioms five_size
end Erdos722.FoldedSystems
