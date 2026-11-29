import Green51SubdivisionExamples

/-! # Fano subdivisions with shared directions -/

namespace Green51SharedRow
open Finset Green53ParityThreshold Green51RetractionBoundary Green51OddSubdivision
open scoped Classical

abbrev Labels (m a:ℕ) := Sum (Slot J m) (Fin a)
abbrev Space (m a:ℕ) := Group V J m × (Fin a → F)
def shared (a:ℕ) : Fin a → F := fun _ => 1
def base (m:ℕ) := direction (fun j:J => (j:V)) m
def value (m a:ℕ) : Labels m a → Space m a
  | .inl q => (base m q,if q.2=none then shared a else 0)
  | .inr i => (0,Pi.single i 1)

theorem base_part (m a:ℕ) (S:Finset (Labels m a)) :
    (∑ z∈S,value m a z).1=∑ q∈S.toLeft,base m q := by
  rw [sum_sum_eq_sum_toLeft_add_sum_toRight,Prod.fst_add,Prod.fst_sum,Prod.fst_sum];simp [value]

theorem segment (m a:ℕ) (R:Finset J) :
    (∑ q∈R ×ˢ (univ:Finset (Option (Fin m))),value m a (.inl q))=
      ((∑ j∈R,(j:V),0),R.card • shared a) := by
  apply Prod.ext
  · rw [Prod.fst_sum];exact block_sum (fun j:J => (j:V)) m R
  · rw [Prod.snd_sum,sum_product];simp [value,Fintype.sum_option]

theorem short_part (m a:ℕ) (T:Finset (Fin a)) :
    (∑ i∈T,value m a (.inr i))=(0,fun i => if i∈T then 1 else 0) := by
  apply Prod.ext
  · simp [Prod.fst_sum,value]
  · funext i
    simp [Prod.snd_sum,Finset.sum_apply,value,Pi.single_apply]

theorem injective (m a:ℕ) : Function.Injective (value m a) := by
  have binj := direction_injective (fun j:J => (j:V)) Subtype.val_injective (fun j => (mem_erase.mp j.property).1) m
  have bn (q:Slot J m) : base m q≠0 := by
    obtain ⟨j,y⟩ := q
    cases y with
    | none =>
      intro e
      exact (mem_erase.mp j.property).1 (congrArg Prod.fst e)
    | some i =>
      intro e
      have eq := congrArg (fun x:Group V J m => x.2 j i) e
      simp [base,direction] at eq
  rintro (q|i) (s|j) h
  · exact congrArg Sum.inl (binj (congrArg Prod.fst h))
  · exact (bn q (congrArg Prod.fst h)).elim
  · exact (bn s (congrArg Prod.fst h.symm)).elim
  · by_contra diff
    have ne : j≠i := fun e => diff (congrArg Sum.inr e.symm)
    have ct := congrArg (fun x:Space m a => x.2 i) h
    simp [value,Pi.single_apply,ne,Ne.symm ne] at ct

end Green51SharedRow

#print axioms Green51SharedRow.Labels
#print axioms Green51SharedRow.Space
#print axioms Green51SharedRow.shared
#print axioms Green51SharedRow.base
#print axioms Green51SharedRow.value
#print axioms Green51SharedRow.base_part
#print axioms Green51SharedRow.segment
#print axioms Green51SharedRow.short_part
#print axioms Green51SharedRow.injective
