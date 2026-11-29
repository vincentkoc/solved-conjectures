import Green53BalancedColourTensor

/-! # Balanced fibres after a surjective linear projection -/

open scoped Pointwise

open Green53QuadraticProfiles Green53PolynomialColours Green53CommonShiftSpace
namespace Green53ColourProducts

local notation "F" => ZMod 2
variable {U W : Type*} [AddCommGroup U] [Module F U] [Fintype U]
  [AddCommGroup W] [Module F W] [Fintype W]

theorem projection_exists (n : ℕ) (le : Module.finrank F U ≤ n) :
    ∃ L : Binary n →ₗ[F] U, Function.Surjective L := by
  classical
  let Z := Binary (n-Module.finrank F U)
  let e : (U × Z) ≃ₗ[F] Binary n := (Module.finBasisOfFinrankEq F _ (n:=n) (by
    simp [Z,Binary,Module.finrank_prod];omega)).equivFun
  let L := (LinearMap.fst F U Z).comp e.symm.toLinearMap
  exact ⟨L,fun u => ⟨e (u,0),by simp [L]⟩⟩

theorem projection_balance {V : Type*} [Fintype V] (f : U → V)
    (bal : uniform_fibres f) (L : W →ₗ[F] U) (onto : Function.Surjective L) :
    uniform_fibres (f ∘ L) := by
  classical
  intro y
  let A : Set U := {x | f x=y}
  obtain ⟨s,hs⟩ := onto.hasRightInverse
  let e : {x // (f ∘ L) x=y} ≃ A × L.ker :=
    { toFun := fun x => (⟨L x.val,x.property⟩,⟨x.val-s (L x.val),by
        change L (x.val-s (L x.val))=0
        rw [map_sub,hs,sub_self]⟩)
      invFun := fun p => ⟨p.2.val+s p.1.val,by
        change f (L (p.2.val+s p.1.val))=y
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
  have k := kernel_cardinality L
  rw [LinearMap.range_eq_top.mpr onto,finrank_top] at k
  have u := Module.natCard_eq_pow_finrank (K := F) (V := U)
  rw [Nat.card_zmod] at u
  change Nat.card {x // (f ∘ L) x=y} * Nat.card V = Nat.card W
  rw [h,mul_right_comm]
  change (Nat.card {x // f x=y} * Nat.card V) * Nat.card L.ker=Nat.card W
  rw [bal y,Nat.card_eq_fintype_card (α:=W),k,← u,mul_comm]
  simp only [Nat.card_eq_fintype_card]

theorem projection_codimension {n : ℕ} (L : Binary n →ₗ[F] U) (onto : Function.Surjective L) :
    Module.finrank F L.ker + Module.finrank F U = n := by
  have rk := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top] at rk
  simpa [Binary,Nat.add_comm] using rk

end Green53ColourProducts

#print axioms Green53ColourProducts.projection_exists
#print axioms Green53ColourProducts.projection_balance
#print axioms Green53ColourProducts.projection_codimension
