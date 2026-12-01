import Erdos722AffineFrameWalkComponents
import Mathlib.GroupTheory.Index

/-! The direction subgroup is the product of the two scalar unit groups.
Its index inside the compositum counts distinct direction cosets there. -/
namespace Erdos722.CompositumPencils
variable {K : Type*} [Field K]

def scalarUnits (S : Subfield K) : Subgroup Kˣ where
  carrier := {u | (u:K)∈S}
  one_mem' := S.one_mem
  mul_mem' := S.mul_mem
  inv_mem' := by
    intro a ha
    change (↑a⁻¹:K)∈S
    simpa only [Units.val_inv_eq_inv_val] using S.inv_mem ha

def unitCorrespondence (S : Subfield K) : Sˣ ≃ scalarUnits S where
  toFun u := ⟨Units.map S.subtype.toMonoidHom u,u.val.2⟩
  invFun u := Units.mk0 ⟨(u.val:K),u.property⟩ (fun h ↦ u.val.ne_zero (congrArg Subtype.val h))
  left_inv _ := Units.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext (Units.ext rfl)

theorem unit_count (S : Subfield K) : Nat.card (scalarUnits S)=Nat.card S-1 := by
  rw [←Nat.card_congr (unitCorrespondence S),Nat.card_units]

theorem product_direction_iff (E F : Subfield K) (w : Kˣ) :
    w∈scalarUnits E⊔scalarUnits F ↔ directionProduct E F (w:K) := by
  rw [Subgroup.mem_sup]
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact ⟨a,ha,a.ne_zero,b,hb,b.ne_zero,rfl⟩
  · rintro ⟨a,ha,na,b,hb,nb,eq⟩
    exact ⟨Units.mk0 a na,ha,Units.mk0 b nb,hb,Units.ext eq.symm⟩

theorem card_relative {G : Type*} [Group G] {A B : Subgroup G} (ab : A≤B) :
    Nat.card A*A.relIndex B=Nat.card B := by
  simpa only [Subgroup.relIndex_bot_left] using Subgroup.relIndex_mul_relIndex ⊥ A B (bot_le : (⊥ : Subgroup G)≤A) ab

theorem product_units_order (E F : Subfield K) :
    Nat.card (scalarUnits E⊔scalarUnits F : Subgroup Kˣ)*(Nat.card (E⊓F : Subfield K)-1)=
      (Nat.card E-1)*(Nat.card F-1) := by
  let A := scalarUnits E
  let B := scalarUnits F
  have meet : A⊓B=scalarUnits (E⊓F) := rfl
  have h₁ := card_relative (le_sup_right : B≤A⊔B)
  have h₂ := card_relative (inf_le_left : A⊓B≤A)
  rw [Subgroup.relIndex_sup_right] at h₁
  rw [Subgroup.inf_relIndex_left] at h₂
  change Nat.card (A⊔B : Subgroup Kˣ)*_=_
  rw [←unit_count (E⊓F),←meet,←unit_count E,←unit_count F]
  change Nat.card (A⊔B : Subgroup Kˣ)*Nat.card (A⊓B : Subgroup Kˣ)=Nat.card A*Nat.card B
  rw [←h₁,←h₂]
  ac_rfl

noncomputable def directionIndex (E F : Subfield K) :=
  (scalarUnits E⊔scalarUnits F).relIndex (scalarUnits (E⊔F))

theorem component_index_product (E F : Subfield K) :
    directionIndex E F*((Nat.card E-1)*(Nat.card F-1))=
      (Nat.card (E⊔F : Subfield K)-1)*(Nat.card (E⊓F : Subfield K)-1) := by
  let H := scalarUnits E⊔scalarUnits F
  have le : H≤scalarUnits (E⊔F) := sup_le
    (fun _ h ↦ (show E≤E⊔F from le_sup_left) h) (fun _ h ↦ (show F≤E⊔F from le_sup_right) h)
  have eq := card_relative le
  change Nat.card H*directionIndex E F=Nat.card (scalarUnits (E⊔F)) at eq
  rw [unit_count] at eq
  rw [←product_units_order,←eq]
  ac_rfl

end Erdos722.CompositumPencils

#print axioms Erdos722.CompositumPencils.scalarUnits
#print axioms Erdos722.CompositumPencils.unitCorrespondence
#print axioms Erdos722.CompositumPencils.unit_count
#print axioms Erdos722.CompositumPencils.product_direction_iff
#print axioms Erdos722.CompositumPencils.card_relative
#print axioms Erdos722.CompositumPencils.product_units_order
#print axioms Erdos722.CompositumPencils.directionIndex
#print axioms Erdos722.CompositumPencils.component_index_product
