import Erdos722PrescribedFieldExtensions

/-! A map on the normalized anchor coordinates, when consistent, determines
exactly one homomorphism out of their generated subfield. -/
namespace Erdos722.SublineInterpolation
variable {K L : Type*} [Field K] [Field L]

def anchorValue (A : Set K) (x : K) (hx : x∈A) : Subfield.closure A :=
  ⟨x,Subfield.subset_closure hx⟩

theorem anchors_determine_restriction (A : Set K) (f h : Subfield.closure A →+* L)
    (eq : ∀ x (hx : x∈A),f (anchorValue A x hx)=h (anchorValue A x hx)) : f=h := by
  let S := Subfield.closure A
  let D := (f.eqLocusField h).map S.subtype
  have incl : S≤D := Subfield.closure_le.mpr (fun x hx ↦ ⟨anchorValue A x hx,eq x hx,rfl⟩)
  ext x
  obtain ⟨y,hy,he⟩ := incl x.property
  exact (show y=x from Subtype.ext he) ▸ hy

def matchesValues (A : Set K) (y : K → L) (f : K →+* L) := ∀ x∈A,f x=y x

def matchesAnchors (A : Set K) (y : K → L) (c : Subfield.closure A →+* L) :=
  ∀ x (hx : x∈A),c (anchorValue A x hx)=y x

theorem anchor_extension_iff (A : Set K) (y : K → L) {c : Subfield.closure A →+* L}
    (hc : matchesAnchors A y c) (f : K →+* L) :
    matchesValues A y f ↔ extendsSubfield (Subfield.closure A) c f := by
  constructor
  · intro hf
    have eq := anchors_determine_restriction A (f.comp (Subfield.closure A).subtype) c
      (fun x hx ↦ (hf x hx).trans (hc x hx).symm)
    exact RingHom.congr_fun eq
  · intro h x hx
    exact (h (anchorValue A x hx)).trans (hc x hx)

theorem anchor_values_count [Finite L] (A : Set K) (y : K → L) {c : Subfield.closure A →+* L}
    (hc : matchesAnchors A y c) :
    letI : Algebra (Subfield.closure A) L := c.toAlgebra
    Nat.card {f : K →+* L // matchesValues A y f} =
      if Module.finrank (Subfield.closure A) K∣Module.finrank (Subfield.closure A) L
      then Module.finrank (Subfield.closure A) K else 0 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (anchor_extension_iff A y hc))]
  exact prescribed_field_count (Subfield.closure A) c

theorem no_anchor_restriction (A : Set K) (y : K → L)
    (h : ¬∃ c : Subfield.closure A →+* L,matchesAnchors A y c) :
    IsEmpty {f : K →+* L // matchesValues A y f} :=
  ⟨fun f ↦ h ⟨f.val.comp (Subfield.closure A).subtype,fun x hx ↦ f.prop x hx⟩⟩

#print axioms anchorValue
#print axioms anchors_determine_restriction
#print axioms matchesValues
#print axioms matchesAnchors
#print axioms anchor_extension_iff
#print axioms anchor_values_count
#print axioms no_anchor_restriction
end Erdos722.SublineInterpolation
