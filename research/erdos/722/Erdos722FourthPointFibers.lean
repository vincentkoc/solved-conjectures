import Erdos722SublineInterpolationSpectrum
import Erdos722BinaryFrameDegrees

/-! At a prescribed frame, the actual point and map counts use only
the pencil tests and the three specified point images. -/
namespace Erdos722.SublineInterpolation
open Finset Matrix OnePoint SublineEmbeddings SublinePencils
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]
variable (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]
variable (t s : OnePoint K) (a : GL (Fin 2) K) (b : GL (Fin 2) L)

def framedMaps := {u : OnePoint K ↪ OnePoint L // (mapsPencil E F u t ∧ mapsPencil E F u s) ∧ carriesFrame a b u}

noncomputable def fourthImages (x : K) : Finset (OnePoint L) :=
  univ.filter fun w ↦ ∃ u : framedMaps E F t s a b,u.val (a • (↑x : OnePoint K))=w

def frameSolutionsEquiv (y : K → L) : framedMaps E F t s a b ≃ solutions E E F F t s a b ∅ y where
  toFun u := ⟨u.val,u.prop.1,u.prop.2,fun _ hx ↦ hx.elim⟩
  invFun u := ⟨u.val,u.prop.1,u.prop.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem fourth_images_eq (f : K →+* L) (x : K) :
    fourthImages E F t s a b x=possiblePoints E E F F a b ∅ f x t s := by
  ext w
  simp only [fourthImages,possiblePoints,mem_filter,mem_univ,true_and]
  exact ⟨fun ⟨u,h⟩ ↦ ⟨frameSolutionsEquiv E F t s a b f u,h⟩,
    fun ⟨u,h⟩ ↦ ⟨(frameSolutionsEquiv E F t s a b f).symm u,h⟩⟩

theorem fourth_fibers_eq (f : K →+* L) (x : K) (w : OnePoint L) :
    Nat.card {u : framedMaps E F t s a b // u.val (a • (↑x : OnePoint K))=w}=
      Nat.card {u : solutions E E F F t s a b ∅ f // u.val (a • (↑x : OnePoint K))=w} := by
  apply Nat.card_congr
  exact {
    toFun := fun u ↦ ⟨frameSolutionsEquiv E F t s a b f u.val,u.prop⟩
    invFun := fun u ↦ ⟨(frameSolutionsEquiv E F t s a b f).symm u.val,u.prop⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }

noncomputable def fourthWithCount (e : ℕ) : Finset K :=
  univ.filter fun x ↦ (x≠0 ∧ x≠1) ∧ (fourthImages E F t s a b x).card=e

theorem fourth_count_eq (f : K →+* L) (e : ℕ) :
    fourthWithCount E F t s a b e=freshWithOptions E E F F a b ∅ f t s e := by
  ext x
  simp [fourthWithCount,freshWithOptions,usedCoordinates,fourth_images_eq E F t s a b f,not_or]

#print axioms framedMaps
#print axioms fourthImages
#print axioms frameSolutionsEquiv
#print axioms fourth_images_eq
#print axioms fourth_fibers_eq
#print axioms fourthWithCount
#print axioms fourth_count_eq
end Erdos722.SublineInterpolation
