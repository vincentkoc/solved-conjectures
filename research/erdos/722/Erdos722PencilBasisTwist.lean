import Erdos722PencilScalarAction
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.FieldTheory.Finite.Basic

/-! Coordinatewise application of an automorphism of the subfield provides
a representative for every possible scalar action. -/
namespace Erdos722.SublinePencils
variable {K : Type*} [Field K]
noncomputable section

theorem lines_of_twist {E : Subfield K} (f : K ≃+ K) (σ : E ≃+* E)
    (hf : ∀ (a : E) (x : K),f ((a:K)*x)=(σ a:K)*f x) : preservesLines E f.toEquiv := by
  intro x y z
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨σ a,?_⟩
    change f z=f x+(σ a:K)*(f y-f x)
    rw [ha,map_add,hf,map_sub]
  · rintro ⟨a,ha⟩
    refine ⟨σ.symm a,f.injective ?_⟩
    rw [map_add,hf,map_sub,σ.apply_symm_apply]
    exact ha

def basisTwist {E : Subfield K} {I : Type*} [Fintype I] (b : Module.Basis I E K)
    (σ : E ≃+* E) : K ≃+ K :=
  (b.equivFun.toAddEquiv.trans (RingEquiv.piCongrRight fun _ : I ↦ σ).toAddEquiv).trans b.equivFun.symm.toAddEquiv

theorem basisTwist_coords {E : Subfield K} {I : Type*} [Fintype I] (b : Module.Basis I E K)
    (σ : E ≃+* E) (x : K) (i : I) : b.equivFun (basisTwist b σ x) i=σ (b.equivFun x i) := by
  change b.equivFun (b.equivFun.symm _) i=_
  rw [b.equivFun.apply_symm_apply]
  rfl

theorem basisTwist_scalar {E : Subfield K} {I : Type*} [Fintype I] (b : Module.Basis I E K)
    (σ : E ≃+* E) (a : E) (x : K) : basisTwist b σ ((a:K)*x)=(σ a:K)*basisTwist b σ x := by
  apply b.equivFun.injective
  funext i
  change b.equivFun (basisTwist b σ (a • x)) i=b.equivFun (σ a • basisTwist b σ x) i
  rw [basisTwist_coords,map_smul,map_smul]
  change σ (a*b.equivFun x i)=σ a*b.equivFun (basisTwist b σ x) i
  rw [map_mul,basisTwist_coords]

#print axioms lines_of_twist
#print axioms basisTwist
#print axioms basisTwist_coords
#print axioms basisTwist_scalar
end
end Erdos722.SublinePencils
