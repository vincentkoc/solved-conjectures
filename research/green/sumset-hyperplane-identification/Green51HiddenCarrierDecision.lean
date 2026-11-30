import Green51HiddenPointTuples

/-! # Deciding which carrier generated a query tuple -/

open scoped Pointwise

namespace Green51AdaptiveFlatIdentification
open Finset Green51HiddenFlatSampling
open scoped Classical
variable {X I : Type*} [Fintype X] [Fintype I] [Nonempty I]

noncomputable def correct (v : X → Finset I) (guess : X → I) : ℕ :=
  (univ.filter (fun x => guess x∈v x)).card
noncomputable def occupied (v : X → Finset I) : ℕ := (univ.filter (fun x => (v x).Nonempty)).card

theorem hits_le_support (v : X → Finset I) (guess : X → I) : correct v guess≤ occupied v := by
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,⟨guess x,(mem_filter.mp hx).2⟩⟩

theorem decoder_attains (v : X → Finset I) : ∃ guess : X → I,correct v guess=occupied v := by
  let g (x : X) := if h : (v x).Nonempty then h.choose else Classical.choice (inferInstance : Nonempty I)
  refine ⟨g,?_⟩
  unfold correct occupied
  apply congrArg Finset.card
  ext x
  simp only [mem_filter,mem_univ,true_and]
  exact ⟨fun h => ⟨g x,h⟩,fun h => by simpa only [g,dif_pos h] using h.choose_spec⟩

theorem support_sum (v : X → Finset I) : occupied v+(univ.filter (fun x => (v x).card=0)).card=Fintype.card X := by
  have e := card_filter_add_card_filter_not (s:=(univ : Finset X)) (fun x => (v x).Nonempty)
  simpa [occupied] using e

end Green51AdaptiveFlatIdentification

#print axioms Green51AdaptiveFlatIdentification.hits_le_support
#print axioms Green51AdaptiveFlatIdentification.decoder_attains
#print axioms Green51AdaptiveFlatIdentification.support_sum
