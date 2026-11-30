import Green51GraphDirectionPairs
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic

/-! # Four-point cosets for two distinct binary directions -/

open scoped Pointwise

open Function
namespace Green51GraphDoubleCovariance
open scoped Classical
local notation "F" => ZMod 2
variable {X : Type*} [AddCommGroup X] [Module F X]

noncomputable def direction_plane (a b : X) : F×F →ₗ[F] X :=
  ((LinearMap.id (R:=F) (M:=F)).smulRight a).coprod ((LinearMap.id (R:=F) (M:=F)).smulRight b)

theorem square_chart {a b : X} (ha : a≠0) (hb : b≠0) (ne : a≠b) :
    ∃ K : Submodule F X, ∃ e : (K×(F×F)) ≃ₗ[F] X, e (0,(1,0))=a ∧ e (0,(0,1))=b := by
  classical
  let L := direction_plane a b
  have nz : a+b≠0 := by
    intro eq
    apply ne
    calc
      a = (a+b)+b := by rw [add_assoc,ZModModule.add_self,add_zero]
      _ = b := by rw [eq,zero_add]
  have inj : Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨i,j⟩ eq
    change i•a+j•b=0 at eq
    have bin (v : F) : v=0 ∨ v=1 := by fin_cases v <;> first | exact Or.inl rfl | exact Or.inr rfl
    rcases bin i with rfl|rfl <;> rcases bin j with rfl|rfl <;> simp_all <;> rfl
  obtain ⟨K,h⟩ := exists_isCompl L.range
  let p := LinearEquiv.ofInjective L inj
  let e := ((LinearEquiv.refl F K).prodCongr p).trans (Submodule.prodEquivOfIsCompl K L.range h.symm)
  refine ⟨K,e,?_,?_⟩
  · change (0:X)+((1:F)•a+(0:F)•b)=a
    simp
  · change (0:X)+((0:F)•a+(1:F)•b)=b
    simp

end Green51GraphDoubleCovariance

#print axioms Green51GraphDoubleCovariance.direction_plane
#print axioms Green51GraphDoubleCovariance.square_chart
