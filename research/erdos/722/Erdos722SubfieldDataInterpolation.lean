import Erdos722PrimeDegreeEmbeddings
import Mathlib.Algebra.Field.Subfield.Basic

/-! Values assigned on a finite set have at most one extension to the
subfield they generate. A full source-field extension is a relative
algebra homomorphism for that assignment. -/
namespace Erdos722.CircleInterpolation
open Finset
variable {K L : Type*} [Field K] [Field L]

def generated (S : Finset K) : Subfield K := Subfield.closure (S:Set K)

def respects (S : Finset K) (w : K → L) (f : generated S →+* L) : Prop :=
  ∀ x (hx : x∈S),f ⟨x,Subfield.subset_closure hx⟩=w x

theorem determined_on_generators (S : Finset K) {f g : generated S →+* L}
    (h : ∀ x (hx : x∈S),f ⟨x,Subfield.subset_closure hx⟩=g ⟨x,Subfield.subset_closure hx⟩) : f=g := by
  ext z
  obtain ⟨x,hx⟩ := z
  apply Subfield.closure_induction (s:=(S:Set K)) (p:=fun x hx ↦ f ⟨x,hx⟩=g ⟨x,hx⟩) _ _ _ _ _ _ hx
  · exact h
  · exact (map_one f).trans (map_one g).symm
  · intro x y hx hy ex ey
    exact (map_add f ⟨x,hx⟩ ⟨y,hy⟩).trans ((congrArg₂ (·+·) ex ey).trans (map_add g _ _).symm)
  · intro x hx ex
    exact (map_neg f ⟨x,hx⟩).trans ((congrArg Neg.neg ex).trans (map_neg g _).symm)
  · intro x hx ex
    exact (map_inv₀ f ⟨x,hx⟩).trans ((congrArg Inv.inv ex).trans (map_inv₀ g _).symm)
  · intro x y hx hy ex ey
    exact (map_mul f ⟨x,hx⟩ ⟨y,hy⟩).trans ((congrArg₂ (·*·) ex ey).trans (map_mul g _ _).symm)

theorem unique_assignment {S : Finset K} {w : K → L} {f g : generated S →+* L}
    (hf : respects S w f) (hg : respects S w g) : f=g :=
  determined_on_generators S fun x hx ↦ (hf x hx).trans (hg x hx).symm

def realizesData (S : Finset K) (w : K → L) (g : K →+* L) : Prop := ∀ x∈S,g x=w x

theorem restriction_agrees {S : Finset K} {w : K → L} (f : generated S →+* L) (hf : respects S w f) (g : K →+* L) :
    realizesData S w g ↔ g.comp (generated S).subtype=f := by
  refine ⟨fun h ↦ unique_assignment (f:=g.comp (generated S).subtype) h hf,?_⟩
  intro eq x hx
  exact (RingHom.congr_fun eq ⟨x,Subfield.subset_closure hx⟩).trans (hf x hx)

def extensionAlgebraEquiv {S : Finset K} {w : K → L} (f : generated S →+* L) (hf : respects S w f) :
    letI := f.toAlgebra
    {g : K →+* L // realizesData S w g} ≃ (K →ₐ[generated S] L) := by
  letI := f.toAlgebra
  exact {
    toFun := fun g ↦ { g.val with commutes' := fun x ↦ RingHom.congr_fun ((restriction_agrees f hf g.val).mp g.property) x }
    invFun := fun g ↦ ⟨g.toRingHom,(restriction_agrees f hf _).mpr (RingHom.ext fun x ↦ g.commutes x)⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }

end Erdos722.CircleInterpolation

#print axioms Erdos722.CircleInterpolation.generated
#print axioms Erdos722.CircleInterpolation.respects
#print axioms Erdos722.CircleInterpolation.determined_on_generators
#print axioms Erdos722.CircleInterpolation.unique_assignment
#print axioms Erdos722.CircleInterpolation.realizesData
#print axioms Erdos722.CircleInterpolation.restriction_agrees
#print axioms Erdos722.CircleInterpolation.extensionAlgebraEquiv
