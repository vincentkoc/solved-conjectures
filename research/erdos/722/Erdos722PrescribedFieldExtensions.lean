import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Field.Subfield.Basic

/-! Count extensions of prescribed coordinates by working over the
subfield they generate, with its specified embedding into the target. -/
namespace Erdos722.SublineInterpolation
variable {K L : Type*} [Field K] [Field L]

def extendsSubfield (S : Subfield K) (c : S →+* L) (f : K →+* L) : Prop :=
  ∀ x : S,f x=c x

def extensionsEquiv (S : Subfield K) (c : S →+* L) :
    letI : Algebra S L := c.toAlgebra
    {f : K →+* L // extendsSubfield S c f} ≃ (K →ₐ[S] L) := by
  let : Algebra S L := c.toAlgebra
  exact {
    toFun := fun f ↦ { f.val with commutes' := f.property }
    invFun := fun f ↦ ⟨f.toRingHom,f.commutes⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }

theorem prescribed_field_count [Finite L] (S : Subfield K) (c : S →+* L) :
    letI : Algebra S L := c.toAlgebra
    Nat.card {f : K →+* L // extendsSubfield S c f}=
      if Module.finrank S K∣Module.finrank S L then Module.finrank S K else 0 := by
  let : Algebra S L := c.toAlgebra
  rw [Nat.card_congr (extensionsEquiv S c)]
  split
  · exact FiniteField.natCard_algHom_of_finrank_dvd ‹_›
  · rename_i no
    have : IsEmpty (K →ₐ[S] L) := ⟨fun f ↦ no (FiniteField.nonempty_algHom_iff_finrank_dvd.mp ⟨f⟩)⟩
    exact Nat.card_of_isEmpty

#print axioms extendsSubfield
#print axioms extensionsEquiv
#print axioms prescribed_field_count
end Erdos722.SublineInterpolation
