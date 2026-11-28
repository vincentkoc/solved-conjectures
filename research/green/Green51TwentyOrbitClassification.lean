import Green51TwentyCodeOrbits
import Green51FiniteCodeCap
import Green51TwentyParameters

/-! # Nine affine orbits of extremal twenty-point sets in twelve dimensions -/

open Finset Green50Downsets Green51TenDimensions Green51SimplexSection Green51AffineCodeOrbits
open Green51TwentyCodeModels Green51TwentyExtremizers
open scoped Classical Pointwise
namespace Green51TwentyOrbitClassification
local notation "F" => ZMod 2
local notation "V" => Cube 12

def SameOrbit (A B : Finset V) : Prop :=
  ∃ (g : V ≃ₗ[F] V) (t : V), A.image (fun x => g x+t) = B

private theorem flat_congr {A B : Finset V} (rel : SameOrbit A B) :
    (∃ p, FlatAt A p) ↔ ∃ q, FlatAt B q := by
  obtain ⟨g,t,rfl⟩ := rel
  have eq : A.image (fun x => g x+t) = (A.image g).image (fun x => t+x) := by
    rw [image_image]
    congr 1
    funext x
    simp [Function.comp_apply,add_comm]
  have single (p : V) : FlatAt (A.image (fun x => g x+t)) (g p) ↔ FlatAt A p := by
    rw [eq]
    unfold FlatAt
    rw [Green51PairedTypes.translated_double]
    exact flat_image g.toLinearMap g.injective A p
  constructor
  · rintro ⟨p,h⟩
    exact ⟨g p,(single p).mpr h⟩
  · rintro ⟨q,h⟩
    obtain ⟨p,rfl⟩ := g.surjective q
    exact ⟨p,(single p).mp h⟩

/-- Nine mutually inequivalent extremizers, without any classification input. -/
theorem nine : ∃ family : Fin 9 → Finset V,
    (∀ i, (family i).card = 20 ∧ ¬∃ p, FlatAt (family i) p) ∧
    (∀ i j, SameOrbit (family i) (family j) → i=j) := by
  let e : Fin 9 ≃ ↥surviving := (finCongr surviving_card.symm).trans surviving.equivFin.symm
  refine ⟨fun i => labelSet (e i).val,?_,?_⟩
  · intro i
    exact ⟨by simp [labelSet,card_image_of_injective _ (injective_site _)],
      (avoids _).mpr (e i).property⟩
  · intro i j h
    exact e.injective (Subtype.ext (orbit_index h))

/-- Under the published upper bound for the full-length even [20,7,8] codes,
a twenty-point set avoids affine three-spaces in its double exactly when it
belongs to one of the nine displayed orbits. Its index is unique. -/
theorem classification (bound : TableBound) (A : Finset V) (size : A.card=20) :
    (¬∃ p, FlatAt A p) ↔ ∃! k : ↥surviving, SameOrbit A (labelSet k.val) := by
  constructor
  · intro avoid
    obtain ⟨a,image,inj,valid⟩ := present A size avoid
    let C := (augmented a).ker
    obtain ⟨k,hk⟩ := exhaustive bound (fun i => (augmented (site i)).ker) optimal
      (fun h => code_index h) C valid
    have relation (j : Fin 21) : SameOrbit A (labelSet j) ↔ Equivalent C (augmented (site j)).ker := by
      rw [←image]
      exact orbit_iff (0 : Fin 20) a (site j) inj
    have rep := (relation k).mpr hk
    have ok : k∈surviving := (avoids k).mp (fun h => avoid ((flat_congr rep).mpr h))
    refine ⟨⟨k,ok⟩,rep,?_⟩
    intro l hl
    have first := energy_eq ((relation l.val).mp hl)
    have second := energy_eq hk
    rw [energy_model] at first second
    exact Subtype.ext ((show Function.Injective pairTotals by decide +kernel) (first.symm.trans second))
  · rintro ⟨k,h,_⟩ has
    exact (avoids k.val).mpr k.property ((flat_congr h).mp has)

end Green51TwentyOrbitClassification
#print axioms Green51TwentyOrbitClassification.nine
#print axioms Green51TwentyOrbitClassification.classification
