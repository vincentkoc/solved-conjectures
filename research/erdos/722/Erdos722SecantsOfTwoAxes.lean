import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Recovering the affine plane of two axes from their secants over a
subfield with at least three elements. -/
namespace Erdos722.SublinePencils
open Set
variable {K : Type*} [Field K]

def axis (E : Subfield K) (x u : K) : Set K := {z | ∃ a : E,z=x+(a:K)*u}

def flat (E : Subfield K) (x u v : K) : Set K :=
  {z | ∃ a b : E,z=x+(a:K)*u+(b:K)*v}

/-- The secants between points on the two axes fill the entire plane.
Dependence of the two directions is permitted. -/
theorem secants_fill (E : Subfield K) (c : E) (hc : c≠0) (h₁ : c≠1) (x u v z : K) :
    z∈flat E x u v ↔ ∃ p∈axis E x u,∃ q∈axis E x v,z∈axis E p (q-p) := by
  constructor
  · rintro ⟨a,b,rfl⟩
    refine ⟨x+(↑(a/(1-c)):K)*u,⟨_,rfl⟩,x+(↑(b/c):K)*v,⟨_,rfl⟩,c,?_⟩
    have hn : (1-(c:K))≠0 := sub_ne_zero.mpr (fun h ↦ h₁ (Subtype.ext h.symm))
    have hz : (c:K)≠0 := fun h ↦ hc (Subtype.ext h)
    push_cast
    field_simp
    ring
  · rintro ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,t,rfl⟩
    refine ⟨(1-t)*a,t*b,?_⟩
    push_cast
    ring

#print axioms axis
#print axioms flat
#print axioms secants_fill
end Erdos722.SublinePencils
