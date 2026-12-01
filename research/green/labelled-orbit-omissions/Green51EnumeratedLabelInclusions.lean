import Green51FiniteSubsetVariation
import Green51OrderedCellSamples

/-! # Bounding labelled inclusion discrepancies by ordered distinct samples -/

open scoped Pointwise

open Finset Green51SparseOrbitCounts
open scoped Classical BigOperators

namespace Green51LabelledOmissions

variable {α : Type*}

noncomputable def tupleSet {r : ℕ} (u : Fin r → α) : Finset α := univ.image u

theorem tuple_mem {r : ℕ} (u : Fin r → α) (p : α) : p∈tupleSet u ↔ ∃ i,u i=p := by
  classical
  simp [tupleSet]

theorem tuple_card {r : ℕ} (u : Fin r → α) (inj : Function.Injective u) : (tupleSet u).card=r := by
  classical
  rw [tupleSet,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

theorem tuple_in_draw {r : ℕ} {D : Finset α} {u : Fin r → α} (hu : u∈distinctDraws D r) :
    tupleSet u ∈ D.powersetCard r := by
  obtain ⟨ins,inj⟩ := (distinct_draws_mem _ _).mp hu
  apply mem_powersetCard.mpr
  refine ⟨?_,tuple_card u inj⟩
  intro p hp
  obtain ⟨j,rfl⟩ := (tuple_mem _ _).mp hp
  exact ins j

theorem tuple_sets (D : Finset α) (r : ℕ) :
    (distinctDraws D r).image tupleSet=D.powersetCard r := by
  classical
  ext S
  constructor
  · intro h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    exact tuple_in_draw hu
  · intro h
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp h
    let e : Fin r ≃ S := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using sz)).symm
    let u : Fin r → α := fun i => (e i).1
    apply mem_image.mpr
    refine ⟨u,(distinct_draws_mem _ _).mpr ⟨fun i => sub (e i).2,Subtype.val_injective.comp e.injective⟩,?_⟩
    ext p
    rw [tuple_mem]
    constructor
    · rintro ⟨j,rfl⟩
      exact (e j).2
    · intro hp
      obtain ⟨j,hj⟩ := e.surjective ⟨p,hp⟩
      exact ⟨j,congrArg Subtype.val hj⟩

theorem ordered_upper (D : Finset α) (r : ℕ) (f g : Finset α → ℝ) :
    orderDifference D r f g ≤ ∑ u∈distinctDraws D r,|f (tupleSet u)-g (tupleSet u)| := by
  classical
  unfold orderDifference
  rw [←tuple_sets]
  exact sum_image_le_of_nonneg (fun _ _ => abs_nonneg _)

end Green51LabelledOmissions

#print axioms Green51LabelledOmissions.tupleSet
#print axioms Green51LabelledOmissions.tuple_mem
#print axioms Green51LabelledOmissions.tuple_card
#print axioms Green51LabelledOmissions.tuple_in_draw
#print axioms Green51LabelledOmissions.tuple_sets
#print axioms Green51LabelledOmissions.ordered_upper
