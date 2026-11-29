import Green33AffineSecantDirections
import Green33HyperbolaCyclicLabels

/-! Actual projective slopes on the parabola and the split hyperbola. -/

open Finset Green33ApproximateCovers Green33Hyperbola
open scoped Classical

namespace Green33AffineSecants

variable {F : Type*} [Field F]

theorem finite_direction {P : Finset (F×F)} {m : F} :
    some m ∈ directions P ↔ HasSlope P m := by
  classical
  rw [mem_directions]
  constructor
  · rintro ⟨a,ha,b,hb,_,sl⟩
    by_cases x : a.1=b.1
    · simp [slope,x] at sl
    refine ⟨a,ha,b,hb,x,?_⟩
    simpa [slope,x,div_eq_iff (sub_ne_zero.mpr x)] using sl
  · rintro ⟨a,ha,b,hb,x,sl⟩
    exact ⟨a,ha,b,hb,fun e => x (congrArg Prod.fst e),
      by simp [slope,x,div_eq_iff (sub_ne_zero.mpr x),sl]⟩

theorem directions_full {P : Finset (F×F)} [Fintype F] (full : AllDirections P) :
    directions P=univ := by
  classical
  apply eq_univ_of_forall
  rintro (_|m)
  · obtain ⟨a,ha,b,hb,x,y⟩ := full.2
    exact mem_directions.mpr ⟨a,ha,b,hb,fun e => y (congrArg Prod.snd e),by simp [slope,x]⟩
  · exact finite_direction.mpr (full.1 m)

theorem missing_split_le [Fintype F] (P : Finset (F×F)) :
    (missingSlopes P).card ≤ (directions P)ᶜ.card := by
  classical
  let f (u : Fˣ) : Option F := some (-(u:F)⁻¹)
  have inj : Function.Injective f := fun x y e =>
    Units.ext (inv_injective (neg_injective (Option.some.inj e)))
  have sub : (missingSlopes P).image f ⊆ (directions P)ᶜ := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    exact mem_compl.mpr (fun h => (mem_filter.mp hu).2 (finite_direction.mp h))
  simpa only [card_image_of_injective _ inj] using card_le_card sub

/-- Only the vertical direction is absent from the parabola. All finite slopes
are strict parameter sums. -/
theorem parabola_budget [Fintype F] (P : Finset (F×F)) (oncurve : ∀ a∈P, a.2=a.1^2) :
    ∃ A : Finset F, A.card=P.card ∧ (strictSums A)ᶜ.card≤(directions P)ᶜ.card := by
  classical
  let A := P.image Prod.fst
  have inj : Set.InjOn Prod.fst (P : Set (F×F)) := by
    intro a ha b hb eq
    exact Prod.ext eq ((oncurve a ha).trans ((congrArg (fun x : F => x^2) eq).trans (oncurve b hb).symm))
  refine ⟨A,card_image_of_injOn inj,?_⟩
  have sub : (strictSums A)ᶜ.image some ⊆ (directions P)ᶜ := by
    intro m hm
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hm
    refine mem_compl.mpr (fun hd => (mem_compl.mp hz) ?_)
    obtain ⟨a,ha,b,hb,x,sl⟩ := finite_direction.mp hd
    rw [oncurve a ha,oncurve b hb] at sl
    apply mem_strictSums.mpr
    refine ⟨a.1,mem_image_of_mem _ ha,b.1,mem_image_of_mem _ hb,x,?_⟩
    apply mul_right_cancel₀ (sub_ne_zero.mpr x)
    linear_combination sl
  simpa only [card_image_of_injective _ (Option.some_injective F)] using card_le_card sub

end Green33AffineSecants

#print axioms Green33AffineSecants.finite_direction
#print axioms Green33AffineSecants.directions_full
#print axioms Green33AffineSecants.missing_split_le
#print axioms Green33AffineSecants.parabola_budget
