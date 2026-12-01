import Green51UniformPoissonInversion

/-! # Bonferroni bounds for arbitrary families of labelled subsets -/

open scoped Pointwise

open Finset Green51PoissonRows
open scoped Classical BigOperators

namespace Green51LabelledOmissions

variable {α : Type*}

noncomputable def extensions (S Y : Finset α) (j : ℕ) : ℝ :=
  (((Y.powersetCard (S.card+j)).filter (S ⊆ ·)).card : ℝ)

theorem extensions_eq (S Y : Finset α) (j : ℕ) :
    extensions S Y j = if S ⊆ Y then ((Y.card-S.card).choose j : ℝ) else 0 := by
  classical
  by_cases h : S ⊆ Y
  · rw [extensions,if_pos h,card_filter_powersetCard_subset S Y _ h (by omega)]
    simp
  · rw [extensions,if_neg h]
    have empty : (Y.powersetCard (S.card+j)).filter (S ⊆ ·) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro R hR
      exact h ((mem_filter.mp hR).2.trans (mem_powersetCard.mp (mem_filter.mp hR).1).1)
    simp [empty]

noncomputable def markedPartial (S Y : Finset α) (k : ℕ) : ℝ :=
  ∑ j∈range (k+1),(-1:ℝ)^j*extensions S Y j

theorem marked_brackets (S Y : Finset α) (k : ℕ) :
    markedPartial S Y (2*k+1) ≤ (if S=Y then (1:ℝ) else 0) ∧
    (if S=Y then (1:ℝ) else 0) ≤ markedPartial S Y (2*k) := by
  classical
  by_cases h : S ⊆ Y
  · have eqv : Y.card-S.card=0 ↔ S=Y := by
      constructor
      · intro z
        exact eq_of_subset_of_card_le h (by omega)
      · rintro rfl
        omega
    simpa [markedPartial,extensions_eq,h,sieveTerm,eqv,add_assoc] using
      (row_bracket (Y.card-S.card) 0 k)
  · have ne : S≠Y := fun e => h (e ▸ Subset.rfl)
    simp [markedPartial,extensions_eq,h,ne]

theorem layer_brackets (A : Finset (Finset α)) (Y : Finset α) (k : ℕ) :
    (∑ S∈A,markedPartial S Y (2*k+1)) ≤ (if Y∈A then (1:ℝ) else 0) ∧
    (if Y∈A then (1:ℝ) else 0) ≤ ∑ S∈A,markedPartial S Y (2*k) := by
  classical
  have id : (∑ S∈A,if S=Y then (1:ℝ) else 0)=(if Y∈A then 1 else 0) := by simp
  rw [←id]
  exact ⟨sum_le_sum fun S _ => (marked_brackets S Y k).1,
    sum_le_sum fun S _ => (marked_brackets S Y k).2⟩

end Green51LabelledOmissions

#print axioms Green51LabelledOmissions.extensions
#print axioms Green51LabelledOmissions.extensions_eq
#print axioms Green51LabelledOmissions.markedPartial
#print axioms Green51LabelledOmissions.marked_brackets
#print axioms Green51LabelledOmissions.layer_brackets
