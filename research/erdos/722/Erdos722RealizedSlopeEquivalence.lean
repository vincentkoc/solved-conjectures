import Erdos722UnmarkedCharacterTransport

/-! # Realizing a linear equivalence of the direction spaces on the design points -/
namespace Erdos722.MotionNormalizer
open Equiv Finset FourPoint LatinFillings MaximalMotions EditSpectrum IndexTwoMotions QuadSwitch PathTransport
  SlopeEdits DiagonalPeriods ThreeColourRows SlopeCensus
noncomputable section
variable {d : ℕ}

def rotateWord (l : Cube d ≃ₗ[F] Cube d) (s : Colour) (v : Datum d) : Datum d :=
  fun i => move s (interpolate v (l.symm (mark i)))

theorem rotate_eval (l : Cube d ≃ₗ[F] Cube d) (s : Colour) (v : Datum d) (x : Cube d) :
    interpolate (rotateWord l s v) (l x)=move s (interpolate v x) := by
  let f (y : Cube d) := move s (interpolate v (l.symm y))
  have aff : Aff f := by
    intro a b c
    change move s (interpolate v (l.symm (a+b+c)))=_
    rw [map_add,map_add,show interpolate v (l.symm a+l.symm b+l.symm c)=_ from interpolate_affine v _ _ _,
      move_add,move_add]
  have e := congrFun (interpolate_unique f aff) (l x)
  change interpolate (rotateWord l s v) (l x)=move s (interpolate v (l.symm (l x))) at e
  simpa only [l.symm_apply_apply] using e

theorem rotation_onto (l : Cube d ≃ₗ[F] Cube d) (s : Colour) : Function.Surjective (rotateWord l s) := by
  apply Finite.surjective_of_injective
  intro v w eq
  funext i
  have k := congrArg (fun z => interpolate z (l (mark i))) eq
  change interpolate (rotateWord l s v) (l (mark i))=interpolate (rotateWord l s w) (l (mark i)) at k
  rw [rotate_eval,rotate_eval,interpolate_mark,interpolate_mark] at k
  exact (linearColour s).injective k

theorem rotation_conjugates (l : Cube d ≃ₗ[F] Cube d) (s : Colour) (v : Datum d) :
    let e := pointForm l.toEquiv s (fun _ => 0)
    MulAut.conj e (shift (interpolate v))=shift (interpolate (rotateWord l s v)) := by
  intro e
  apply Equiv.ext
  intro q
  obtain ⟨⟨x,a⟩,rfl⟩ := e.surjective q
  change e (shift (interpolate v) (e.symm (e (x,a))))=_
  rw [e.symm_apply_apply,shift_apply,shift_apply]
  change (l x,move s (a+interpolate v x)+0)=(l x,move s a+0+interpolate (rotateWord l s v) (l x))
  rw [rotate_eval,move_add,add_zero,add_zero]

local instance : Fintype Colour := fintypePerm
theorem primal_exists : ∀ r : Colour,∃ s : Colour,∀ i a,dot (primary (r i)) (move s a)=dot (primary i) a := by
  decide +kernel

theorem realization {W Z : RowSpace d} (pw : purePart W=W) (pz : purePart Z=Z) (r : Colour)
    (l : Cube d ≃ₗ[F] Cube d) (axesEq : ∀ i x,x∈axes W i ↔ l x∈axes Z (r i)) :
    ∃ e : Perm (Point d),e∈Subgroup.normalizer (fields d) ∧ Conjugates e (rowFields W) (rowFields Z) := by
  obtain ⟨s,hs⟩ := primal_exists r
  let e := pointForm l.toEquiv s (fun _ => 0)
  have normal : e∈Subgroup.normalizer (fields d) := form_normalizes _ _ _ fun x y z => by
    change l (x+y+z)=l x+l y+l z
    rw [map_add,map_add]
  have valueEq (v : Datum d) (x : Cube d) (i) :
      value (rotateWord l s v) (l x) (r i)=value v x i := by rw [value,rotate_eval,hs];rfl
  have pass (v : Datum d) : Annihilates v W ↔ Annihilates (rotateWord l s v) Z := by
    rw [←flat_axes pw,←flat_axes pz]
    constructor
    · intro h j y hy
      obtain ⟨i,rfl⟩ := r.surjective j
      obtain ⟨x,rfl⟩ := l.surjective y
      change value _ _ _=value _ 0 _
      rw [←l.map_zero,valueEq,valueEq]
      exact h i x ((axesEq i x).mpr hy)
    · intro h i x hx
      have k := h (r i) (l x) ((axesEq i x).mp hx)
      change value _ _ _=value _ 0 _ at k
      rw [←l.map_zero,valueEq,valueEq] at k
      exact k
  refine ⟨e,normal,fun p => ⟨?_,?_⟩⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨_,(pass v).mp hv,rotation_conjugates l s v⟩
  · rintro ⟨w,hw,eq⟩
    obtain ⟨v,rfl⟩ := rotation_onto l s w
    exact ⟨v,(pass v).mpr hw,(MulAut.conj e).injective (eq.trans (rotation_conjugates l s v).symm)⟩

#print axioms rotate_eval
#print axioms realization
end
end Erdos722.MotionNormalizer
