import Green51AffineFibreObstruction
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # A coset of a codimension-one subspace is a linear fibre -/

open scoped Pointwise

namespace Green51BoundaryPairs
open Green51HyperplaneForms Finset Module
open scoped Pointwise Classical
variable {G : Type*} [AddCommGroup G] [Module F G] [Module.Finite F G]

theorem codimension_one_form (W : Submodule F G) (dim : finrank F W+1=finrank F G) :
    ∃ l : G →ₗ[F] F, l≠0 ∧ l.ker=W := by
  have rank := W.finrank_quotient_add_finrank
  let e : (G ⧸ W) ≃ₗ[F] F := LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_self]; omega)
  let l := e.toLinearMap.comp W.mkQ
  have onto : Function.Surjective l := e.surjective.comp W.mkQ_surjective
  obtain ⟨x,hx⟩ := onto 1
  refine ⟨l, fun eq => zero_ne_one (by simpa only [eq,LinearMap.zero_apply] using hx),?_⟩
  ext y
  change e (W.mkQ y)=0 ↔ _
  rw [map_eq_zero_iff e e.injective]
  exact Submodule.Quotient.mk_eq_zero W

theorem coset_is_fibre (W : Submodule F G) (dim : finrank F W+1=finrank F G) (p : G) :
    ∃ l : G →ₗ[F] F, l≠0 ∧ ∀ y : G, l y=l p ↔ y∈p +ᵥ (W : Set G) := by
  obtain ⟨l,hl,hker⟩ := codimension_one_form W dim
  refine ⟨l,hl,fun y => ⟨fun eq => ?_,?_⟩⟩
  · refine ⟨y-p,?_,by change p+(y-p)=y; abel⟩
    rw [←hker]
    change l (y-p)=0
    simp [map_sub,eq]
  · rintro ⟨z,hz,rfl⟩
    have h : l z=0 := show z∈l.ker from hker.symm ▸ hz
    change l (p+z)=l p
    simp [map_add,h]

end Green51BoundaryPairs

#print axioms Green51BoundaryPairs.codimension_one_form
#print axioms Green51BoundaryPairs.coset_is_fibre
