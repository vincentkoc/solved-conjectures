import Green51ElevenConeNormalForm
import Green51ElevenConeDescent

/-! # One orbit of extremal eighteen-point sets -/

open Finset Green50Downsets Green51TenDimensions Green51CompletionModels Green51NineteenRelations
open Green51TwentyOrbitClassification Green51FrameExtension Green51TwentyLabelCount
namespace Green51ElevenCone
local notation "F" => ZMod 2

theorem normalized_base {B : Finset Base} (size : B.card=18) (avoid : ¬∃ p,FlatAt B p) :
    SameOrbit (B.map embed) ((model 5).erase (site 5 12)) := by
  obtain ⟨g,t,eq,ha⟩ := normalized size avoid
  refine ⟨g,t,?_⟩
  have er := Finset.image_erase (f:=fun x => g x+t)
    (fun x y h => g.injective (add_right_cancel h)) (cone B) apex
  rw [eq,ha] at er
  simpa only [cone,erase_insert (fresh B)] using er

theorem one_orbit {A B : Finset Base} (a : A.card=18) (b : B.card=18)
    (ha : ¬∃ p,FlatAt A p) (hb : ¬∃ p,FlatAt B p) :
    ∃ (g : Base ≃ₗ[F] Base) (t : Base),A.image (fun x => g x+t)=B :=
  descend a b (orbit_trans (normalized_base a ha) (reverse_orbit (normalized_base b hb)))

end Green51ElevenCone
#print axioms Green51ElevenCone.one_orbit
