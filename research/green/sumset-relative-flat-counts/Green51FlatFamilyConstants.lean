import Green51BinaryQuotientCount
import Mathlib.Data.Fintype.Sigma

/-! # Counting affine carriers by dividing surjective fibre presentations -/

open scoped Pointwise

namespace Green51AffineCountConcentration
open Finset Green53BasisHoles Green51FlatMultiplicityLaw Green51FixedCodimensionFlats
open scoped Classical

theorem carrier_onto (d r : ℕ) : Function.Surjective (@outputCarrier d r) := by
  intro S
  obtain ⟨f,hf,y,he⟩ := mem_family.mp S.property
  exact ⟨(⟨f,hf⟩,y),Subtype.ext he⟩

theorem presentation_equiv {d r : ℕ} (S : Carrier d r) :
    Nonempty (OutputAut r ≃ {v : Presentation d r // outputCarrier v=S}) := by
  obtain ⟨v,rfl⟩ := carrier_onto d r S
  have same (u : OutputAut r) : outputCarrier (post u v)=outputCarrier v := by
    apply Subtype.ext
    ext x
    change x∈fibre (u.toLinearMap.comp v.1.val) (u v.2) ↔ x∈fibre v.1.val v.2
    simp [fibre]
  let f := fun u : OutputAut r => (⟨post u v,same u⟩ : {w : Presentation d r // outputCarrier w=outputCarrier v})
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩⟩
  · intro u z eqn
    apply LinearEquiv.ext
    intro y
    obtain ⟨x,rfl⟩ := v.1.property y
    exact congrArg (fun w : {w : Presentation d r // outputCarrier w=outputCarrier v} => w.val.1.val x) eqn
  · intro w
    obtain ⟨u,hu,_⟩ := (same_presentation v w.val).mp w.property.symm
    exact ⟨u,Subtype.ext hu⟩

theorem family_identity (d r : ℕ) :
    (flatFamily d r).card*Nat.card (OutputAut r)=
      (univ.filter (fun f : Hom d r => Function.Surjective f)).card*2^r := by
  letI : Fintype (OutputAut r) := Fintype.ofInjective (fun g : OutputAut r => (g : Cube r → Cube r)) DFunLike.coe_injective
  have eqn (S : Carrier d r) : Fintype.card {v : Presentation d r // outputCarrier v=S}=Fintype.card (OutputAut r) :=
    (Fintype.card_congr (presentation_equiv S).some).symm
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv (@outputCarrier d r))
  rw [Fintype.card_sigma] at h
  simp only [eqn,sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod] at h
  rw [Nat.card_eq_fintype_card]
  simpa [Carrier,Cube,Fintype.card_fun,ZMod.card,Fintype.card_subtype] using h

end Green51AffineCountConcentration

#print axioms Green51AffineCountConcentration.carrier_onto
#print axioms Green51AffineCountConcentration.presentation_equiv
#print axioms Green51AffineCountConcentration.family_identity
