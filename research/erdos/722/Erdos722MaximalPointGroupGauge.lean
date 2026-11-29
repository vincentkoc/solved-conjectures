import Erdos722MaximalMotionFactorization
import Erdos722FullPointMotionCount

/-! # Recovering the affine motion frame from a largest point group -/
namespace Erdos722.MaximalMotions
open Equiv Finset QuadCompletion QuadSwitch FourPoint PathTransport
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

def motionGroup (hd : 3≤d) (a : AllFillings d) : AddSubgroup (Cube d → Fibre) :=
  letI := shiftAction d hd
  AddAction.stabilizer _ a

theorem mem_motionGroup (hd : 3≤d) (a : AllFillings d) (t : Cube d → Fibre) :
    t∈motionGroup hd a ↔ Preserves (pathArray d hd) t a := (preserves_iff_translate ..).symm

theorem motion_group_order (hd : 3≤d) (a : AllFillings d) :
    Nat.card (motionGroup hd a)=Nat.card (automorphisms (design d hd a)) := by
  rw [point_group_motions,←all_motion_card hd a]
  exact Nat.card_congr (Equiv.subtypeEquivRight (mem_motionGroup hd a))

private theorem motion_agreement (hd : 3≤d) (a : AllFillings d) (t u : motionGroup hd a) :
    TripleClosed (fun x => t.val x=u.val x) := by
  intro x y z hx hy hz
  exact agreement_closed (full_compatible d (pathArray d hd) a) _ _
    ((mem_motionGroup ..).mp t.prop) ((mem_motionGroup ..).mp u.prop) hx hy hz

def restrict (hd : 3≤d) (a : AllFillings d) : motionGroup hd a →+ (Option (Fin d) → Fibre) where
  toFun t i := t.val (mark i)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem restrict_injective (hd : 3≤d) (a : AllFillings d) : Function.Injective (restrict hd a) := by
  intro t u eq
  exact Subtype.ext (funext (extend_marks (motion_agreement hd a t u) (fun i => congrFun eq i)))

def basisEquiv (hd : 3≤d) (a : AllFillings d)
    (maximal : Nat.card (automorphisms (design d hd a))=4^(d+1)) :
    motionGroup hd a ≃+ (Option (Fin d) → Fibre) := by
  classical
  apply AddEquiv.ofBijective (restrict hd a)
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨restrict_injective hd a,?_⟩
  rw [← Nat.card_eq_fintype_card,motion_group_order,maximal]
  simp [Fibre]

def maximalFrame (hd : 3≤d) (a : AllFillings d)
    (maximal : Nat.card (automorphisms (design d hd a))=4^(d+1)) : Frame d where
  extend := (motionGroup hd a).subtype.comp (basisEquiv hd a maximal).symm.toAddMonoidHom
  recover v i := congrFun ((basisEquiv hd a maximal).apply_symm_apply v) i
  agreement v w := motion_agreement hd a ((basisEquiv hd a maximal).symm v) ((basisEquiv hd a maximal).symm w)

theorem maximal_group_gauge (hd : 3≤d) (a : AllFillings d)
    (maximal : Nat.card (automorphisms (design d hd a))=4^(d+1)) :
    ∃ g : Cube d → (Fibre ≃+ Fibre), (∀ v, g 0 v=v) ∧ ∀ t, Preserves (pathArray d hd) t a ↔
      ∃ u, Offset (cubeRule d) u ∧ ∀ x, t x=g x (u x) := by
  let F := maximalFrame hd a maximal
  have two : 2≤d := by omega
  refine ⟨F.gauge two,F.gauge_origin two,fun t => ?_⟩
  rw [←F.frame_range two,←mem_motionGroup]
  constructor
  · intro h
    let z : motionGroup hd a := ⟨t,h⟩
    exact ⟨basisEquiv hd a maximal z,congrArg Subtype.val ((basisEquiv hd a maximal).symm_apply_apply z)⟩
  · rintro ⟨v,rfl⟩
    exact ((basisEquiv hd a maximal).symm v).prop

#print axioms motion_group_order
#print axioms restrict_injective
#print axioms basisEquiv
#print axioms maximalFrame
#print axioms maximal_group_gauge
end
end Erdos722.MaximalMotions
