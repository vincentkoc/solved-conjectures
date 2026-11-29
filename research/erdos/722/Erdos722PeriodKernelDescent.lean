import Erdos722BinaryPeriodCharacters

/-! # Descent of a codimension-one period condition through a surjective restriction -/
namespace Erdos722.IndexTwoMotions
open FourPoint LatinFillings
noncomputable section

def periods (q : Quasigroup) : AddSubgroup Word where
  carrier := {u | Period q u}
  zero_mem' := fun x => by rw [add_zero]
  add_mem' := by
    intro a b ha hb x
    change Period q a at ha
    change Period q b at hb
    rw [←add_assoc,hb,ha]
  neg_mem' := by
    intro a ha x
    simpa only [add_assoc,neg_add_cancel,add_zero] using ((show Period q a from ha) (x+ -a)).symm

/-- If a binary kernel is an intersection of local period conditions, every
proper local condition in that intersection cuts out the whole kernel. -/
theorem descend {X : Type*} [AddCommGroup X] (R : X →+ Word) (onto : Function.Surjective R)
    (χ : X →+ ZMod 2) (q : Quasigroup) (inside : ∀ x,χ x=0 → Period q (R x))
    {z : X} (bad : ¬Period q (R z)) : ∃ ψ : Word →+ ZMod 2,
      (∀ x,ψ (R x)=χ x) ∧ (∀ v,Period q v ↔ ψ v=0) ∧ ∃ v,ψ v≠0 := by
  have nz : χ z≠0 := fun h => bad (inside z h)
  have same : ∀ a b : ZMod 2,a≠0 → b≠0 → a=b := by decide
  have cut (x : X) : Period q (R x) ↔ χ x=0 := by
    refine ⟨fun h => ?_,inside x⟩
    by_contra ne
    have hx := inside (z-x) (by rw [map_sub,same _ _ nz ne,sub_self])
    have both := (periods q).add_mem hx h
    apply bad
    change R z∈periods q
    simpa only [←map_add,sub_add_cancel] using both
  have ker : R.ker≤χ.ker := by
    intro x h
    apply (cut x).mp
    rw [show R x=0 from h]
    exact (periods q).zero_mem
  let ψ := R.liftOfSurjective onto ⟨χ,ker⟩
  have eq (x : X) : ψ (R x)=χ x :=
    R.liftOfRightInverse_comp_apply _ _ _ _
  refine ⟨ψ,eq,?_,R z,fun h => nz ((eq z).symm.trans h)⟩
  intro v
  obtain ⟨x,rfl⟩ := onto v
  rw [eq,cut]

#print axioms descend
end
end Erdos722.IndexTwoMotions
