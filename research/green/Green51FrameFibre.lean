import Green51FrameMass
import Green51TwentyOrbitClassification
/-! # Affine changes determined by the reference frame -/

open Finset Green50Downsets Green51FrameGrowth Green51TwentyOrbitClassification
open scoped Classical Pointwise
namespace Green51FrameMass
local notation "F" => ZMod 2
local notation "V" => Cube 12

abbrev Change := (V ≃ₗ[F] V) × V
def applyChange (a : Change) (x : V) : V := a.1 x+a.2

theorem determined {g h : Change} (sites : ∀ i : Fin 13,applyChange g (vertex i)=applyChange h (vertex i)) :
    g=h := by
  obtain ⟨g,s⟩ := g
  obtain ⟨h,t⟩ := h
  have eq := sites 0
  change g 0+s=h 0+t at eq
  have st : s=t := by simpa using eq
  subst t
  suffices g.toLinearMap=h.toLinearMap by
    exact Prod.ext (LinearEquiv.toLinearMap_injective this) rfl
  apply (Pi.basisFun F (Fin 12)).ext
  intro i
  rw [Pi.basisFun_apply]
  exact add_right_cancel (sites i.succ)

/-- For a fixed site set, the same number of affine maps realize each image in its orbit. -/
theorem same_fibre (A B : Finset V) (eq : SameOrbit A B) :
    Nat.card {a : Change // A.image (applyChange a)=B} =
      Nat.card {a : Change // A.image (applyChange a)=A} := by
  obtain ⟨g,t,rfl⟩ := eq
  let after (a:Change) : Change := (a.1.trans g,g a.2+t)
  let before (a:Change) : Change := (a.1.trans g.symm,g.symm (a.2-t))
  have af (a:Change) (x:V) : applyChange (after a) x=g (applyChange a x)+t := by
    simp [applyChange,after,add_assoc]
  have be (a:Change) (x:V) : applyChange (before a) x=g.symm (applyChange a x-t) := by
    simp [applyChange,before,sub_eq_add_neg,add_assoc]
  symm
  apply Nat.card_congr
  refine ⟨fun a => ⟨after a.val,?_⟩,fun b => ⟨before b.val,?_⟩,?_,?_⟩
  · calc
      A.image (applyChange (after a.val))=(A.image (applyChange a.val)).image (fun x=>g x+t) := by
        rw [image_image];exact image_congr (fun x _=>af _ x)
      _ = _ := by rw [a.property]
  · calc
      A.image (applyChange (before b.val))=(A.image (applyChange b.val)).image (fun x=>g.symm (x-t)) := by
        rw [image_image];exact image_congr (fun x _=>be _ x)
      _ = _ := by rw [b.property,image_image];simp [Function.comp_def]
  · intro a
    apply Subtype.ext
    apply determined
    intro j
    simp [be,af]
  · intro b
    apply Subtype.ext
    apply determined
    intro j
    simp [be,af]

end Green51FrameMass
#print axioms Green51FrameMass.determined
#print axioms Green51FrameMass.same_fibre
