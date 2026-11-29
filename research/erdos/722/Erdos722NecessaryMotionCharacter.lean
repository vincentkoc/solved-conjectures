import Erdos722AffineBlockRestriction
import Erdos722PeriodKernelDescent
import Erdos722SimpleCharacterCount

/-! # Every codimension-one intersection with a maximal centre has rank-one character -/
namespace Erdos722.IndexTwoMotions
open Finset QuadCompletion QuadSwitch FourPoint LatinFillings PathTransport MaximalMotions EditSpectrum
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

theorem axis_kernel {ψ : Word →+ ZMod 2} {w : Fibre} (zero : ∀ j : Fin 3,ψ (Pi.single j w)=0)
    {v : Word} (onLine : ∀ j,v j=0 ∨ v j=w) : ψ v=0 := by
  rw [←form_mask ψ]
  change (∑ j,dot (mask ψ j) (v j))=0
  apply sum_eq_zero
  intro j _
  rcases onLine j with h|h
  · simp [h,dot]
  · rw [h,←form_single,form_mask,zero]

theorem necessary_character (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (b : AllFillings d)
    {m : Datum d} (nz : m≠0) (cut : ∀ v,field g v∈motionGroup hd b ↔ form m v=0) : Simple m := by
  obtain ⟨z,nz'⟩ := form_active nz
  have fails : ¬∀ B,Period (gaugePull g B (b B)) (restriction B z) :=
    fun ok => nz' ((cut _).mp ((field_preserves hd g u b z).mpr ok))
  obtain ⟨B,bad⟩ := Classical.not_forall.mp fails
  have inside (x : Datum d) (hx : form m x=0) := (field_preserves hd g u b x).mp ((cut _).mpr hx) B
  obtain ⟨ψ,eq,localCut,active⟩ := descend (restriction B) (restriction_onto B) (form m) _ inside bad
  obtain ⟨w,wn,zero⟩ := common_line active localCut
  exact ⟨w,wn,fun i => (form_single m i w).symm.trans ((eq _).symm.trans
    (axis_kernel zero (restrict_axis B i w)))⟩

#print axioms axis_kernel
#print axioms necessary_character
end
end Erdos722.IndexTwoMotions
