import Erdos722PlaneAnnihilatorMasks
import Erdos722PlaneBlockDetectors

/-! # Simplicity of a binary character is preserved and reflected by block restriction -/
namespace Erdos722.PlaneSpectrum
open Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions EditSpectrum IndexTwoMotions IndexFourMotions
open scoped Classical
noncomputable section
variable {d : ℕ}

def pullMask (B : Block d) (m : Word) := mask ((form m).comp (restriction B))

theorem form_pull (B : Block d) (m : Word) : form (pullMask B m)=(form m).comp (restriction B) := form_mask _

theorem pull_injective (B : Block d) : Function.Injective (pullMask B) := by
  intro m n h
  apply form_injective
  apply AddMonoidHom.ext
  intro x
  obtain ⟨v,rfl⟩ := restriction_onto B x
  have eq := congrArg (fun t => form t v) h
  simpa only [form_pull,AddMonoidHom.comp_apply] using eq

theorem pull_add (B : Block d) (m n : Word) : pullMask B (m+n)=pullMask B m+pullMask B n := by
  apply form_injective
  rw [form_sum,form_pull,form_pull,form_pull,form_sum]
  rfl

theorem pull_zero (B : Block d) : pullMask B 0=0 := by
  apply form_injective
  rw [form_pull,form_zero_mask,form_zero_mask]
  rfl

private theorem scalar_blind {I : Type*} [Fintype I] [DecidableEq I] (m : I → Fibre) (w : Fibre) :
    (∀ i,dot (m i) w=0) ↔ ∀ z : I → ZMod 2,form m (fun i => z i • w)=0 := by
  constructor
  · intro h z
    change (∑ i,dot (m i) (z i • w))=0
    apply sum_eq_zero
    intro i _
    rcases (by decide : ∀ a : ZMod 2,a=0 ∨ a=1) (z i) with e|e
    · simp [e,dot]
    · simpa only [e,one_smul] using h i
  · intro h i
    have e : (fun j => Pi.single (M:=fun _ : I => ZMod 2) i 1 j • w)=Pi.single i w := by
      funext j
      by_cases eq : j=i
      · subst j;simp
      · simp [Pi.single,Function.update_of_ne eq]
    simpa only [e,form_single] using h (Pi.single i 1)

theorem pull_simple (B : Block d) (m : Word) : Simple (pullMask B m) ↔ Simple m := by
  have dir (w : Fibre) : (∀ i,dot (pullMask B m i) w=0) ↔ ∀ j,dot (m j) w=0 := by
    rw [scalar_blind,scalar_blind]
    have eq (z : Scalars d) : form (pullMask B m) (fun i => z i • w)=form m (fun j => scalarRead B z j • w) := by
      change form (pullMask B m) (liftScalar w z)=_
      rw [form_pull,AddMonoidHom.comp_apply,show restriction B (liftScalar w z)=(fun j => scalarRead B z j • w) from funext (restrict_scalar B z w)]
    exact ⟨fun h t => by obtain ⟨z,rfl⟩ := scalar_onto B t;exact (eq z).symm.trans (h z),
      fun h z => (eq z).trans (h _)⟩
  exact exists_congr fun w => and_congr_right fun _ => dir w

#print axioms pull_simple
end
end Erdos722.PlaneSpectrum