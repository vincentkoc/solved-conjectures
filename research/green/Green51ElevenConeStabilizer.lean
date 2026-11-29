import Green51ElevenConeNormalForm
import Green51ElevenConeRestriction

/-! # The stabilizer of a cone with a unique apex -/

open Finset Green50Downsets Green51TenDimensions Green51NineteenRelations
open Green51CompletionModels Green51NineteenSpectrum Green51ApexMarker
namespace Green51ElevenCone
local notation "F" => ZMod 2

theorem unique_apex {B : Finset Base} (size : B.card=18) (avoid : ¬∃ p,FlatAt B p)
    {x : Ambient} (mark : Marked (cone B) x) : x=apex := by
  obtain ⟨g,t,eq,ha⟩ := normalized size avoid
  have h := push mark g t
  rw [eq] at h
  let k : ↥accepted := ⟨5,by decide +kernel⟩
  have key := (row_of_mark k h).2
  exact g.injective (add_right_cancel (key.trans ha.symm))

theorem fixed_apex {B : Finset Base} (size : B.card=18) (avoid : ¬∃ p,FlatAt B p)
    (g : Motion Ambient) (h : (cone B).image (act g)=cone B) : act g apex=apex := by
  have m := push (mark_apex B) g.1 g.2
  change Marked ((cone B).image (act g)) (act g apex) at m
  rw [h] at m
  exact unique_apex size avoid m

def stabilizes {V : Type*} [AddCommGroup V] [Module F V] [DecidableEq V] (A : Finset V) :=
  {a : Motion V // A.image (act a)=A}

theorem lift_stable (B : Finset Base) (h : stabilizes B) : (cone B).image (act (extend h.val))=cone B := by
  have base : (B.map embed).image (act (extend h.val))=B.map embed := by
    calc
      _ = (B.image (act h.val)).map embed := by
        simp only [map_eq_image,image_image,Function.comp_def,extend_base]
      _ = _ := congrArg (fun s : Finset Base => s.map embed) h.property
  simp only [cone,image_insert,extend_apex,base]

theorem stabilizer_count {B : Finset Base} (size : B.card=18) (avoid : ¬∃ p,FlatAt B p)
    (hz : 0∈B) (axes : ∀ i,Pi.single i 1∈B) :
    Nat.card (stabilizes B)=Nat.card (stabilizes (cone B)) := by
  let f (a : stabilizes B) : stabilizes (cone B) := ⟨extend a.val,lift_stable B a⟩
  apply Nat.card_congr (Equiv.ofBijective f _)
  constructor
  · intro a b eq
    exact Subtype.ext (extend_injective (congrArg Subtype.val eq))
  · intro g
    have atApex := fixed_apex size avoid g.val g.property
    have er := Finset.image_erase (f:=act g.val)
      (fun x y e => g.val.1.injective (add_right_cancel e)) (cone B) apex
    rw [g.property,atApex] at er
    simp only [cone,erase_insert (fresh B)] at er
    obtain ⟨h,all⟩ := layer_motion hz axes g.val er
    have base : (B.image (act h)).map embed = (B.map embed).image (act g.val) := by
      simp only [map_eq_image,image_image,Function.comp_def,all]
    have stable : B.image (act h)=B := Finset.map_injective embed (base.trans er)
    refine ⟨⟨h,stable⟩,Subtype.ext (motion_ext ((extend_apex h).trans atApex.symm) ?_)⟩
    intro x
    exact (extend_base h x).trans (all x).symm

end Green51ElevenCone
#print axioms Green51ElevenCone.stabilizer_count
