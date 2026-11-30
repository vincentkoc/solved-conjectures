import Green39AffineSliceExtensions

/-! # Exact counts with forced present and forced absent positions on a uniform slice -/

open Finset Green39SliceExtensions
open scoped Classical

namespace Green39PrescribedGapPositions

variable {G : Type*} [Fintype G]

/-- Delete the forced positions. The remaining sample is completely free in the complement
of the prescribed positions of either kind. -/
theorem forcing (F B : Finset G) (k : ℕ) (sep : Disjoint F B) (room : F.card≤k) :
    (good (fun A => F⊆A ∧ Disjoint A B) k).card =
      (Fintype.card G-F.card-B.card).choose (k-F.card) := by
  classical
  let S := (F∪B)ᶜ
  have remove (A : Finset G) (ha : A∈good (fun A => F⊆A ∧ Disjoint A B) k) :
      A\F∈S.powersetCard (k-F.card) := by
    obtain ⟨sz,sub,avoid⟩ := mem_good.mp ha
    refine mem_powersetCard.mpr ⟨?_,by rw [card_sdiff_of_subset sub,sz]⟩
    intro x hx
    have h := mem_sdiff.mp hx
    exact mem_compl.mpr (fun v => (mem_union.mp v).elim h.2 (disjoint_left.mp avoid h.1))
  have inverse (U : Finset G) (hu : U∈S.powersetCard (k-F.card)) :
      F∪U∈good (fun A => F⊆A ∧ Disjoint A B) k := by
    obtain ⟨inc,sz⟩ := mem_powersetCard.mp hu
    have clear (x) (h : x∈U) := mem_compl.mp (inc h)
    have dis : Disjoint F U := disjoint_left.mpr (fun x hx hu => clear x hu (mem_union_left _ hx))
    refine mem_good.mpr ⟨by rw [card_union_of_disjoint dis,sz];omega,subset_union_left,?_⟩
    exact disjoint_left.mpr (fun x hx hb => (mem_union.mp hx).elim
      (fun hf => disjoint_left.mp sep hf hb) (fun h => clear x h (mem_union_right _ hb)))
  have count : (good (fun A => F⊆A ∧ Disjoint A B) k).card=(S.powersetCard (k-F.card)).card := by
    apply card_bij (fun A _ => A\F) remove
    · intro A ha C hc eq
      have subA := (mem_good.mp ha).2.1
      have subC := (mem_good.mp hc).2.1
      ext x
      by_cases hx : x∈F
      · exact iff_of_true (subA hx) (subC hx)
      · have a : x∈A\F ↔ x∈C\F := by rw [eq]
        simpa [hx] using a
    · intro U hu
      refine ⟨F∪U,inverse U hu,?_⟩
      have sub := (mem_powersetCard.mp hu).1
      ext x
      by_cases hx : x∈F
      · have out : x∉U := fun h => mem_compl.mp (sub h) (mem_union_left _ hx)
        simp [hx,out]
      · simp [hx]
  rw [count,card_powersetCard,show S.card=_ from card_compl _,card_union_of_disjoint sep,Nat.sub_add_eq]

#print axioms forcing

end Green39PrescribedGapPositions
