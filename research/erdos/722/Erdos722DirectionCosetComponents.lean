import Erdos722AlternatingPencilComponents
import Erdos722ScalarDirectionIndices

/-! On a fixed compositum line the ordered-pair components are indexed
exactly by the quotient of scalar directions, including every quotient class. -/
namespace Erdos722.CompositumPencils
open Finset OnePoint SublinePencils
open scoped Classical
variable {K : Type*} [Field K] (E F : Subfield K)

abbrev localDirections := scalarUnits (E⊔F)
abbrev directionClasses := localDirections E F ⧸ (scalarUnits E⊔scalarUnits F).subgroupOf (localDirections E F)
def classOf (u : localDirections E F) : directionClasses E F := u

theorem classes_card : Nat.card (directionClasses E F)=directionIndex E F := rfl

theorem all_classes : Function.Surjective (classOf E F) := QuotientGroup.mk_surjective

theorem class_eq_product (u v : localDirections E F) : classOf E F u=classOf E F v ↔
    ∃ w : K,directionProduct E F w ∧ (v.val:K)=(u.val:K)*w := by
  rw [classOf,classOf,QuotientGroup.eq]
  change u.val⁻¹*v.val∈scalarUnits E⊔scalarUnits F ↔ _
  rw [product_direction_iff]
  have ne := u.val.ne_zero
  constructor
  · intro h
    refine ⟨_,h,?_⟩
    simp only [Units.val_mul,Units.val_inv_eq_inv_val,←mul_assoc,mul_inv_cancel₀ ne,one_mul]
  · rintro ⟨w,hw,ev⟩
    simpa only [Units.val_mul,Units.val_inv_eq_inv_val,ev,←mul_assoc,inv_mul_cancel₀ ne,one_mul] using
      (show directionProduct E F w from hw)

variable [DecidableEq K] [Fintype K] [Fintype E] [Fintype F]

theorem connected_iff_walk (x u y v : K) (hu : u≠0) :
    connected (design E∪design F) ∞ (finiteFrame x u) (finiteFrame y v) ↔ Walk E F x u y v := by
  refine ⟨?_,walk_connected E F hu⟩
  intro h
  obtain ⟨z,w,walk,eq⟩ := connected_coordinates E F hu h
  have h₁ : y=z := OnePoint.coe_eq_coe.mp (congrArg Prod.fst eq)
  have h₂ : y+v=z+w := OnePoint.coe_eq_coe.mp (congrArg Prod.snd eq)
  have vw : v=w := by rw [h₁] at h₂;exact add_left_cancel h₂
  rwa [h₁,vw]

theorem connected_iff_class (x y : ↥(E⊔F)) (u v : localDirections E F) :
    connected (design E∪design F) ∞ (finiteFrame (x:K) (u.val:K)) (finiteFrame (y:K) (v.val:K)) ↔
      classOf E F u=classOf E F v := by
  rw [connected_iff_walk E F _ _ _ _ u.val.ne_zero,frame_walk_iff,class_eq_product]
  have pos : ∃ t∈E⊔F,(y:K)=(x:K)+(u.val:K)*t := by
    refine ⟨((y:K)-x)/(u.val:K),(E⊔F).div_mem ((E⊔F).sub_mem y.property x.property) u.property,?_⟩
    field_simp
    ring
  exact and_iff_right pos

end Erdos722.CompositumPencils

#print axioms Erdos722.CompositumPencils.localDirections
#print axioms Erdos722.CompositumPencils.directionClasses
#print axioms Erdos722.CompositumPencils.classOf
#print axioms Erdos722.CompositumPencils.classes_card
#print axioms Erdos722.CompositumPencils.all_classes
#print axioms Erdos722.CompositumPencils.class_eq_product
#print axioms Erdos722.CompositumPencils.connected_iff_walk
#print axioms Erdos722.CompositumPencils.connected_iff_class
