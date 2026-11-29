import Erdos722AffinePlaneColourConditions
import Erdos722ExactPointGroupCuts

/-! # The exact one-table construction for a direction line -/
namespace Erdos722.SlopeEdits
open Equiv Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions EditSpectrum
  IndexTwoMotions RigidityDistance
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

theorem line_edit (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d))
    {c : Fibre} (hc : c≠0) {x : Cube d} (nx : x≠0) :
    ∃ b : AllFillings d,(changed (cosets g u) b).card=1 ∧
      automorphisms (design d hd b)=slopeGroup g c (Submodule.span (ZMod 2) {x}) := by
  let U := Submodule.span (ZMod 2) ({x} : Set (Cube d))
  let χ := (dotHom c).comp (pairAt x true)
  have read (v : Datum d) : χ v=slope c v x := by
    change dotHom c (evalAt x v+evalAt 0 v)=_
    rw [map_add]
    rfl
  have test (v : Datum d) : Flat c U v ↔ form (mask χ) v=0 := by
    rw [form_mask,read,flat_iff]
    exact Submodule.span_le.trans Set.singleton_subset_iff
  have simple : Simple (mask χ) := by
    obtain ⟨w,nw,blind⟩ := (show ∀ c : Fibre,∃ w : Fibre,w≠0 ∧ dot c w=0 by decide) c
    refine ⟨w,nw,fun j => ?_⟩
    rw [←form_single,form_mask]
    change dot c (evalAt x (Pi.single j w)+evalAt 0 (Pi.single j w))=0
    rw [eval_axis,eval_axis]
    exact (show ∀ k z : Fibre,dot k z=0 → ∀ a b : ZMod 2,dot k (a • z+b • z)=0 by decide) c w blind _ _
  have fail : ¬U ≤ (⊥ : Submodule (ZMod 2) (Cube d)) := by
    intro le
    exact nx (le (Submodule.subset_span (Set.mem_singleton x)))
  obtain ⟨f,w,_,bad⟩ := separates hc fail
  have active : mask χ≠0 := by
    intro z
    apply bad
    rw [test,z]
    simp [form,dot]
  obtain ⟨b,dist,grp⟩ := one_edit_points hd g u active simple
  refine ⟨b,dist,grp.trans ?_⟩
  ext p
  exact exists_congr fun v => and_congr_left fun _ => (test v).symm

#print axioms line_edit
end
end Erdos722.SlopeEdits
