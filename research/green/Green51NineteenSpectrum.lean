import Green51CompletionProfiles
import Green51CompletionFlats
import Green51SaturatedNineteen

/-! # Fifteen affine types of nineteen-point sets with flat-free doubles -/

open Finset Green50Downsets Green51TenDimensions Green51TwentyOrbitClassification
open Green51FrameMaps Green51FrameRows Green51FrameCatalogue Green51FrameGrowth Green51FrameExtension
open Green51FrameExhaustion Green51TwentyLabelCount Green51CompletionRows Green51CompletionModels
open Green51CompletionFlats Green51NineteenCompletions
namespace Green51NineteenSpectrum
local notation "V" => Cube 12

def accepted : Finset (Fin 23) := univ.filter (fun i => i∉rejected)

theorem accepted_card : accepted.card=15 := by decide

private theorem normalized (A : Finset V) (size : A.card=19) (avoid : ¬∃ p,FlatAt A p) :
    ∃ i : ↥accepted,SameOrbit A (model i.val) := by
  obtain ⟨B,⟨g,t,h⟩,hf⟩ := normalize A
    (Green51FlatSections.columns_span Green51NineteenLabels.nineteen_affine (by decide) A (by omega) avoid)
  have rel : SameOrbit A B := ⟨g,t,h⟩
  have inj : Function.Injective (fun y => g y+t) := fun _ _ e => g.injective (add_right_cancel e)
  obtain ⟨C,hC,bc⟩ := at19 B (by rw [←h,card_image_of_injective _ inj,size]) hf
    (preserves_avoidance rel avoid)
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hC
  obtain ⟨j,hj,ea⟩ := List.getElem_of_mem ha
  have len : (models 6).length=23 := by decide
  let i : Fin 23 := ⟨j,by omega⟩
  have eq : (models 6).getD j []=a := by
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,ea]
  have result : SameOrbit A (model i) := by
    change SameOrbit A (sites (labels ((models 6).getD j [])))
    exact eq ▸ orbit_trans rel bc
  refine ⟨⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩⟩,result⟩
  intro bad
  exact preserves_avoidance result avoid (contains i bad)

private theorem empty_seed : (completions seed).card=0 := by
  classical
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro y h
  obtain ⟨fresh,ext⟩ := (mem_filter.mp h).2
  exact ext.2 (saturated.2.2 _ (ssubset_insert fresh))

private theorem only_zero (i : ↥accepted) : counts i.val=0 ↔ i.val=14 :=
  (show ∀ j : Fin 23, j∈accepted → (counts j=0 ↔ j=14) by decide +kernel) i.val i.property

theorem seed_model : SameOrbit seed (model 14) := by
  obtain ⟨i,rel⟩ := normalized seed seed_size seed_avoids
  have zero := ((completions_card_congr rel).trans (number _)).symm.trans empty_seed
  have eq := (only_zero i).mp zero
  simpa only [eq] using rel

theorem accepted_avoids (i : ↥accepted) : ¬∃ p,FlatAt (model i.val) p := by
  classical
  by_cases h : counts i.val=0
  · rw [(only_zero i).mp h]
    exact preserves_avoidance seed_model seed_avoids
  · have pos : 0<(completions (model i.val)).card := by rw [number]; omega
    obtain ⟨x,hx⟩ := card_pos.mp pos
    have ext := (mem_filter.mp hx).2.2
    rintro ⟨p,flat⟩
    exact ext.2 ⟨p,Green51FlatSections.flat_mono (subset_insert _ _) flat⟩

private theorem unique_profile : Function.Injective (fun i : ↥accepted => profiles i.val) := by
  decide +kernel

/-- Every nineteen-point avoiding set belongs to exactly one of the fifteen displayed affine orbits. -/
theorem classification (A : Finset V) (size : A.card=19) :
    (¬∃ p,FlatAt A p) ↔ ∃! i : ↥accepted,SameOrbit A (model i.val) := by
  constructor
  · intro avoid
    obtain ⟨i,rel⟩ := normalized A size avoid
    refine ⟨i,rel,?_⟩
    intro j other
    apply unique_profile
    change profiles j.val=profiles i.val
    rw [←(table j.val).2.1,←(table i.val).2.1,←parents_congr other,←parents_congr rel]
  · rintro ⟨i,rel,_⟩
    exact preserves_avoidance (reverse_orbit rel) (accepted_avoids i)

/-- The set of reachable twenty-point types is a complete invariant. -/
theorem parents_iff {A B : Finset V} (a : A.card=19) (b : B.card=19)
    (ha : ¬∃ p,FlatAt A p) (hb : ¬∃ p,FlatAt B p) :
    parents A=parents B ↔ SameOrbit A B := by
  refine ⟨?_,parents_congr⟩
  intro eq
  obtain ⟨i,ra⟩ := normalized A a ha
  obtain ⟨j,rb⟩ := normalized B b hb
  have ij : i=j := unique_profile (by
    change profiles i.val=profiles j.val
    rw [←(table i.val).2.1,←(table j.val).2.1,←parents_congr ra,←parents_congr rb,eq])
  exact orbit_trans ra (reverse_orbit (ij ▸ rb))

def values : Finset ℕ := {0,4,5,6,8,12,36,64}

/-- Exact spectrum of the number of individual choices for the twentieth point. -/
theorem spectrum (n : ℕ) : (∃ A : Finset V,A.card=19 ∧ (¬∃ p,FlatAt A p) ∧
    (completions A).card=n) ↔ n∈values := by
  have row_values : accepted.image counts=values := by decide +kernel
  rw [←row_values]
  constructor
  · rintro ⟨A,size,avoid,rfl⟩
    obtain ⟨i,rel⟩ := normalized A size avoid
    exact mem_image.mpr ⟨i.val,i.property,((completions_card_congr rel).trans (number _)).symm⟩
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact ⟨model i,(table i).2.2,accepted_avoids ⟨i,hi⟩,number _⟩

/-- The single saturated orbit is recognizable by its thirty eight-point zero sums. -/
theorem saturated_iff {A : Finset V} (size : A.card=19) (avoid : ¬∃ p,FlatAt A p) :
    ((completions A).card=0 ↔ SameOrbit A seed) ∧
    ((completions A).card=0 ↔ (octads A).card=30) := by
  classical
  have first : (completions A).card=0 ↔ SameOrbit A seed := by
    constructor
    · intro h
      obtain ⟨i,rel⟩ := normalized A size avoid
      have eq := (only_zero i).mp (((completions_card_congr rel).trans (number _)).symm.trans h)
      rw [eq] at rel
      exact orbit_trans rel (reverse_orbit seed_model)
    · intro h
      exact (completions_card_congr h).trans empty_seed
  refine ⟨first,fun h => (octads_eq (first.mp h)).trans seed_octads,?_⟩
  intro h
  by_contra nonzero
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero nonzero)
  have choices := possible A size ⟨x,(mem_filter.mp hx).2⟩
  rw [h] at choices
  exact (by decide : 30∉({27,28,29,31,32,33,35,37,45}:Finset ℕ)) choices

end Green51NineteenSpectrum
#print axioms Green51NineteenSpectrum.accepted_card
#print axioms Green51NineteenSpectrum.seed_model
#print axioms Green51NineteenSpectrum.accepted_avoids
#print axioms Green51NineteenSpectrum.classification
#print axioms Green51NineteenSpectrum.parents_iff
#print axioms Green51NineteenSpectrum.spectrum
#print axioms Green51NineteenSpectrum.saturated_iff
