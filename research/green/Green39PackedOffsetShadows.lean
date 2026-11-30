import Green39HeavyWindowPacking

/-! # Difference-set shadows for heavy translates in an abelian group -/

open Finset
open scoped Classical Pointwise

namespace Green39PackedOffsetShadows

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def shift (x : G) (D : Finset G) : Finset G := D.image (x+·)

/-- The possible sample points for an output window with starting point y. -/
def lens (y : G) (W : Finset G) : Finset G := W.image (y-·)

theorem size_shift (x : G) (D : Finset G) : (shift x D).card=D.card :=
  card_image_of_injective _ (fun _ _ h => add_left_cancel h)

theorem size_lens (y : G) (W : Finset G) : (lens y W).card=W.card :=
  card_image_of_injective _ (fun _ _ h => sub_right_inj.mp h)

theorem lens_iff {a y : G} {W : Finset G} : a∈lens y W ↔ y-a∈W := by
  constructor
  · rintro h
    obtain ⟨c,hc,rfl⟩ := mem_image.mp h
    simpa only [sub_sub_cancel] using hc
  · intro h
    exact mem_image.mpr ⟨y-a,h,sub_sub_cancel ..⟩

def shadow (C D : Finset G) : Finset G := C.biUnion fun j => shift j (D-D)

theorem size_shadow (C D : Finset G) : (shadow C D).card ≤ C.card*(D-D).card :=
  card_biUnion_le_card_mul _ _ _ (fun j _ => (size_shift j _).le)

theorem overlap {i j : G} {D : Finset G} (h : ¬Disjoint (shift i D) (shift j D)) :
    i∈shift j (D-D) := by
  obtain ⟨x,hi,hj⟩ := Finset.not_disjoint_iff.mp h
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
  obtain ⟨v,hv,eq⟩ := mem_image.mp hj
  refine mem_image.mpr ⟨v-u,mem_sub.mpr ⟨v,hv,u,hu,rfl⟩,?_⟩
  change j+(v-u)=i
  calc
    _ = (j+v)-u := by abel
    _ = (i+u)-u := by rw [show j+v=i+u from eq]
    _ = _ := by abel

theorem descriptor [Fintype G] (D T : Finset G) (r : ℕ) (positive : 0<D.card) :
    ∃ C : Finset G, C.card*D.card ≤ r*T.card ∧
      ∀ i : G, i∉shadow C D → r*(T ∩ shift i D).card < D.card := by
  obtain ⟨C,_,budget,dominates⟩ := Green39HeavyWindowPacking.certificate
    (univ : Finset G) (fun i => shift i D) T r positive
  refine ⟨C,budget,?_⟩
  intro i outside
  by_contra! heavy
  obtain ⟨j,hj,hit⟩ := dominates i (mem_univ _) heavy
  exact outside (mem_biUnion.mpr ⟨j,hj,overlap hit⟩)

#print axioms size_shift
#print axioms size_lens
#print axioms lens_iff
#print axioms size_shadow
#print axioms overlap
#print axioms descriptor

end Green39PackedOffsetShadows
