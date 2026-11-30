import Erdos722InternalQuartetLabels

/-! Exact numbers of folded charts containing a given quartet. -/

namespace Erdos722.FoldedSystems
open OnePoint Finset
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

noncomputable def labels (B : Finset K) : Finset (OnePoint K) := by
  classical
  exact univ.filter fun t ↦ B ∈ row t

noncomputable def internalLabels (B : Finset K) : Finset K := by
  classical
  exact B.filter fun t ↦ B ∈ row (↑t : OnePoint K)

omit [CharP K 2] in
theorem mem_labels (B : Finset K) (t : OnePoint K) : t ∈ labels B ↔ B ∈ row t := by
  classical
  simp [labels]

omit [CharP K 2] in
theorem mem_internalLabels (B : Finset K) (t : K) :
    t ∈ internalLabels B ↔ t ∈ B ∧ B ∈ row (↑t : OnePoint K) := by
  classical
  simp [internalLabels]

theorem labels_card (B : Finset K) (hB : B.card = 4) :
    (labels B).card = (internalLabels B).card + 1 := by
  classical
  obtain ⟨w, ⟨hw, hrow⟩, hu⟩ := unique_external B hB
  have subset : (internalLabels B).map finiteLabel ⊆ B.map finiteLabel :=
    fun z hz ↦ by
      obtain ⟨t, ht, rfl⟩ := mem_map.mp hz
      exact (mem_finiteLabel _ _).mpr ((mem_internalLabels B t).mp ht).1
  have he : labels B = insert w ((internalLabels B).map finiteLabel) := by
    ext z
    rw [mem_labels, mem_insert]
    constructor
    · intro hz
      by_cases h : z ∈ B.map finiteLabel
      · obtain ⟨t, ht, rfl⟩ := mem_map.mp h
        exact Or.inr ((mem_finiteLabel _ _).mpr ((mem_internalLabels _ _).mpr ⟨ht,hz⟩))
      · exact Or.inl (hu z ⟨h,hz⟩)
    · rintro (rfl|hz)
      · exact hrow
      · obtain ⟨t,ht,rfl⟩ := mem_map.mp hz
        exact ((mem_internalLabels _ _).mp ht).2
  rw [he, card_insert_of_notMem (fun h ↦ hw (subset h)), card_map]

theorem internal_filter {a b c d : K} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    internalLabels {a,b,c,d} = ({a,b,c,d} : Finset K).filter
      (fun t ↦ secondCoeff a b c d = t*firstCoeff a b c d) := by
  ext t
  rw [mem_internalLabels,mem_filter]
  exact and_congr_right fun ht ↦ internal_criterion hab hac had hbc hbd hcd ht

/-- There is one external label. Internal labels contribute zero, one, or all four. -/
theorem exact_multiplicity {a b c d : K} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (labels {a,b,c,d}).card =
      if firstCoeff a b c d = 0 then (if secondCoeff a b c d = 0 then 5 else 1)
      else (if secondCoeff a b c d / firstCoeff a b c d ∈ ({a,b,c,d} : Finset K) then 2 else 1) := by
  have hc : ({a,b,c,d} : Finset K).card = 4 := by simp [hab,hac,had,hbc,hbd,hcd]
  rw [labels_card _ hc, internal_filter hab hac had hbc hbd hcd]
  split_ifs with hz hs
  · simp [hz,hs,hc]
  · simp [hz,hs]
  all_goals
    have eqn (t : K) : secondCoeff a b c d = t*firstCoeff a b c d ↔
        t = secondCoeff a b c d / firstCoeff a b c d := by
      rw [eq_div_iff hz, eq_comm]
    simp only [eqn]
  · simp [Finset.filter_eq', *]
  · simp [Finset.filter_eq', *]

theorem one_two_five (B : Finset K) (hB : B.card = 4) :
    (labels B).card = 1 ∨ (labels B).card = 2 ∨ (labels B).card = 5 := by
  obtain ⟨a,b,c,d,h₁,h₂,h₃,h₄,h₅,h₆,rfl⟩ := card_eq_four.mp hB
  rw [exact_multiplicity h₁ h₂ h₃ h₄ h₅ h₆]
  split_ifs <;> decide

#print axioms labels_card
#print axioms exact_multiplicity
#print axioms one_two_five
end Erdos722.FoldedSystems
