import Erdos722DistinctCircleSimilarities
import Erdos722SublinePencilCovariance

open Matrix OnePoint Finset
open scoped Matrix

namespace Erdos722.OffPencil
open Erdos722.HoleGeometry Erdos722.SublinePencils

variable {K : Type*}

def liftSet (A : Finset K) : Finset (OnePoint K) :=
  A.map ⟨OnePoint.some,OnePoint.coe_injective⟩

theorem lift_injective : Function.Injective (liftSet (K := K)) := by
  exact Finset.map_injective _

theorem lift_avoids (A : Finset K) : ∞ ∉ liftSet A := by
  intro h
  obtain ⟨_,_,eq⟩ := mem_map.mp h
  exact OnePoint.coe_ne_infty _ eq

variable [Field K] [DecidableEq K]

theorem finite_coordinates (B : Finset (OnePoint K)) (finite : ∞ ∉ B) :
    liftSet (B.image coord) = B := by
  ext p
  cases p with
  | infty => exact iff_of_false (lift_avoids _) finite
  | coe x =>
    change _ ∈ (B.image coord).map _ ↔ _
    change (⟨OnePoint.some,OnePoint.coe_injective⟩ : K ↪ OnePoint K) x ∈ _ ↔ _
    rw [mem_map']
    constructor
    · intro h
      obtain ⟨y,hy,eq⟩ := mem_image.mp h
      cases y with
      | infty => exact (finite hy).elim
      | coe a => exact (show a=x from eq) ▸ hy
    · intro h
      exact mem_image.mpr ⟨↑x,h,rfl⟩

noncomputable def affineMatrix (a b : K) (ha : a ≠ 0) : GL (Fin 2) K :=
  GeneralLinearGroup.mkOfDetNeZero !![a,b;0,1] (by simpa [det_fin_two] using ha)

theorem affine_finite (a b : K) (ha : a ≠ 0) (x : K) :
    affineMatrix a b ha • (↑x : OnePoint K) = ↑(a*x+b) := by
  simp [affineMatrix,smul_some_eq_ite,mul_comm,add_comm]

theorem affine_infty (a b : K) (ha : a ≠ 0) :
    affineMatrix a b ha • (∞ : OnePoint K) = ∞ := by
  simp [affineMatrix,smul_infty_eq_ite]

theorem lift_scalar (a b : K) (ha : a ≠ 0) (B : Finset K) :
    liftSet (scalarImage a b B) = move (affineMatrix a b ha) (liftSet B) := by
  ext p
  simp only [liftSet,scalarImage,move,mem_map,mem_image,Function.Embedding.coeFn_mk,MulAction.toPerm_apply]
  constructor
  · rintro ⟨y,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨↑x,⟨x,hx,rfl⟩,affine_finite a b ha x⟩
  · rintro ⟨z,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨a*x+b,⟨x,hx,rfl⟩,(affine_finite a b ha x).symm⟩

end Erdos722.OffPencil

#print axioms Erdos722.OffPencil.finite_coordinates
#print axioms Erdos722.OffPencil.lift_scalar
