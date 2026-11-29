import Green52AffineDerivatives
import Green53CommonShiftSteps

/-! # Horizontal directions of a quadratic graph and their restriction to a correcting space -/

open scoped Pointwise

open Finset
open scoped Classical Pointwise
namespace Green53CommonShiftSpace

local notation "F" => ZMod 2
variable {U V : Type*} [AddCommGroup U] [Module F U] [Fintype U]
  [AddCommGroup V] [Module F V] [Fintype V]

theorem horizontal_quadratic (f : U → V) (B : U →ₗ[F] U →ₗ[F] V)
    (quad : ∀ a x,f x+f (x+a)=B a x+(f 0+f a)) :
    ∃ H : Submodule F U,Module.finrank F U ≤ Module.finrank F H+(Fintype.card V-1) ∧
      ∀ a∈H,∃ x,f x=f (x+a) := by
  classical
  obtain ⟨T,inside,td⟩ := Green52AffineDerivatives.twofold_quadratic f B quad
  let Q := T.mkQ.comp (LinearMap.inl F U V)
  refine ⟨Q.ker,?_,?_⟩
  · have h := Q.finrank_range_add_finrank_ker
    have le := Submodule.finrank_le Q.range
    have eq' := T.finrank_quotient_add_finrank
    omega
  · intro a ha
    have h : (a,(0:V))∈T := (Submodule.Quotient.mk_eq_zero T).mp (show Q a=0 from ha)
    obtain ⟨x,hx⟩ := (Green50QuadraticGraphs.twofold_fibre f a 0).mp (inside h)
    refine ⟨x,?_⟩
    calc f x = (f x+f (x+a))+f (x+a) := by rw [add_assoc,ZModModule.add_self,add_zero]
         _ = f (x+a) := by rw [hx,zero_add]

theorem restriction_kernel (B : U →ₗ[F] U →ₗ[F] V) (H T : Submodule F U) :
    ∃ W : Submodule F U,W ≤ H ∧ (∀ w∈W,∀ u∈T,B w u=0) ∧
      Module.finrank F H ≤ Module.finrank F W+Module.finrank F T*Module.finrank F V := by
  let Q := (B.compl₂ T.subtype).comp H.subtype
  let W := Q.ker.map H.subtype
  refine ⟨W,?_,?_,?_⟩
  · rintro _ ⟨a,_,rfl⟩
    exact a.property
  · rintro _ ⟨a,ha,rfl⟩ u hu
    exact DFunLike.congr_fun (show Q a=0 from ha) (⟨u,hu⟩ : T)
  · have same : Module.finrank F W=Module.finrank F Q.ker := Submodule.finrank_map_subtype_eq H Q.ker
    have h := Q.finrank_range_add_finrank_ker
    have le := Submodule.finrank_le Q.range
    rw [Module.finrank_linearMap] at le
    omega

end Green53CommonShiftSpace

#print axioms Green53CommonShiftSpace.horizontal_quadratic
#print axioms Green53CommonShiftSpace.restriction_kernel
