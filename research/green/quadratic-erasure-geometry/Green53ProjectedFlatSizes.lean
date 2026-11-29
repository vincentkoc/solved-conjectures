import Green53InjectiveFlatGeometry

/-! # Counting a binary affine or linear flat after a surjective projection -/

open scoped Pointwise

namespace Green53ErasedGeometry

local notation "F" => ZMod 2
variable {U W : Type*} [AddCommGroup U] [Module F U] [AddCommGroup W] [Module F W]
  [Finite U] [Finite W]

theorem projection_count (L : W →ₗ[F] U) (onto : Function.Surjective L) (A : Set U) :
    Nat.card (L ⁻¹' A)=Nat.card A * 2^Module.finrank F L.ker := by
  classical
  obtain ⟨s,hs⟩ := onto.hasRightInverse
  let e : (L ⁻¹' A) ≃ A × L.ker :=
    { toFun := fun x => (⟨L x.val,x.property⟩,⟨x.val-s (L x.val),by
        change L (x.val-s (L x.val))=0
        rw [map_sub,hs,sub_self]⟩)
      invFun := fun p => ⟨p.2.val+s p.1.val,by
        change L (p.2.val+s p.1.val) ∈ A
        rw [map_add,show L p.2.val=0 from p.2.property,zero_add,hs]
        exact p.1.property⟩
      left_inv := fun x => Subtype.ext (sub_add_cancel ..)
      right_inv := fun p => by
        apply Prod.ext <;> apply Subtype.ext
        · change L (p.2.val+s p.1.val)=p.1.val
          rw [map_add,show L p.2.val=0 from p.2.property,zero_add,hs]
        · change p.2.val+s p.1.val-s (L (p.2.val+s p.1.val))=p.2.val
          rw [map_add,show L p.2.val=0 from p.2.property,zero_add,hs,add_sub_cancel_right] }
  have h := Nat.card_congr e
  rw [Nat.card_prod] at h
  rw [Module.natCard_eq_pow_finrank (K:=F) (V:=L.ker),Nat.card_zmod] at h
  exact h

theorem affine_count (S : AffineSubspace F U) (hit : (S : Set U).Nonempty) :
    Nat.card S=2^Module.finrank F S.direction := by
  obtain ⟨x,hx⟩ := hit
  let p : S := ⟨x,hx⟩
  haveI : Nonempty S := ⟨p⟩
  let e : S.direction ≃ S := Equiv.vaddConst p
  rw [←Nat.card_congr e,Module.natCard_eq_pow_finrank (K:=F),Nat.card_zmod]

theorem linear_preimage_rank (L : W →ₗ[F] U) (onto : Function.Surjective L) (H : Submodule F U) :
    Module.finrank F (H.comap L)=Module.finrank F H+Module.finrank F L.ker := by
  have h := projection_count L onto (H : Set U)
  change Nat.card (H.comap L)=Nat.card H*2^Module.finrank F L.ker at h
  rw [Module.natCard_eq_pow_finrank (K:=F) (V:=H.comap L),
    Module.natCard_eq_pow_finrank (K:=F) (V:=H),Nat.card_zmod,←pow_add] at h
  exact Nat.pow_right_injective (by decide : 2≤2) h

theorem affine_preimage_rank (L : W →ₗ[F] U) (onto : Function.Surjective L)
    (S : AffineSubspace F U) (hit : (S : Set U).Nonempty) :
    Module.finrank F (S.comap L.toAffineMap).direction=Module.finrank F S.direction+Module.finrank F L.ker := by
  obtain ⟨v,hv⟩ := hit
  obtain ⟨w,rfl⟩ := onto v
  have h := projection_count L onto (S : Set U)
  change Nat.card (S.comap L.toAffineMap)=Nat.card S*2^Module.finrank F L.ker at h
  rw [affine_count _ ⟨w,hv⟩,affine_count _ ⟨L w,hv⟩,←pow_add] at h
  exact Nat.pow_right_injective (by decide : 2≤2) h

end Green53ErasedGeometry

#print axioms Green53ErasedGeometry.projection_count
#print axioms Green53ErasedGeometry.affine_count
#print axioms Green53ErasedGeometry.linear_preimage_rank
#print axioms Green53ErasedGeometry.affine_preimage_rank
