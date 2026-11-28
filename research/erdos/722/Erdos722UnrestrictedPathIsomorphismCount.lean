import Erdos722FibreAgreementLoci
import Erdos722AffineAnchorTranslations

/-! # An affine basis determines every unrestricted point isomorphism -/
namespace Erdos722.PathTransport
open Equiv Finset QuadCompletion QuadSwitch FourPoint
open scoped Classical
noncomputable section

theorem basis_agreement {d : ℕ} (C : Cube d → Prop)
    (law : ∀ x y z, C x → C y → C z → C (x+y+z))
    (start : ∀ x∈affineBasisMarks d, C x) : ∀ x, C x := by
  let B := Pi.basisFun (ZMod 2) (Fin d)
  have zero := start 0 (mem_insert_self ..)
  let U : Submodule (ZMod 2) (Cube d) :=
    { carrier := {x | C x}
      zero_mem' := zero
      add_mem' := fun hx hy => by simpa only [Set.mem_ofPred_eq,add_zero] using law _ _ 0 hx hy zero
      smul_mem' := fun a x hx => by
        rcases (show ∀ a : ZMod 2, a=0 ∨ a=1 by decide +kernel) a with rfl|rfl
        · simpa only [Set.mem_ofPred_eq,zero_smul] using zero
        · simpa only [Set.mem_ofPred_eq,one_smul] using hx }
  have span : Submodule.span (ZMod 2) (Set.range B)≤U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact start (B i) (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))
  rw [B.span_eq] at span
  exact fun x => span (show x∈(⊤ : Submodule (ZMod 2) (Cube d)) from trivial)

attribute [local instance] cubeOrder cubeDec

/-- Counting all point isomorphisms, after choosing a base numbering for the rigid matching. -/
theorem isomorphism_count {d m : ℕ} (coord : Cube d ≃ Fin (m+4)) (large : 7≤m+4)
    {P T : Rule (Cube d × Fibre)}
    (src : Compatible (cubeRule d) (pathMatching coord) P)
    (dst : Compatible (cubeRule d) (pathMatching coord) T)
    (hyp : FibreHypotheses (cubeRule d) (pathMatching coord)) :
    Nat.card {e : Perm (Cube d × Fibre) // e.finsetCongr.finsetCongr P.blocks=T.blocks} ≤ 4^(d+1) := by
  let E := {e : Perm (Cube d × Fibre) // e.finsetCongr.finsetCongr P.blocks=T.blocks}
  choose t eq using fun e : E => all_path_isomorphisms coord large src dst hyp e.prop
  let restrict (e : E) (x : affineBasisMarks d) := t e x.val
  have inj : Function.Injective restrict := by
    intro f g same
    have h := basis_agreement (fun x => t f x=t g x) (fun i j k hi hj hk => by
      have h := agreement_closed src (t f) (t g) (T:=T) (eq f ▸ f.prop) (eq g ▸ g.prop) hi hj hk
      exact h) (fun x hx => congrFun same ⟨x,hx⟩)
    exact Subtype.ext ((eq f).trans ((congrArg (pointForm (1 : Perm (Cube d)) 1) (funext h)).trans (eq g).symm))
  have le := Nat.card_le_card_of_injective restrict inj
  change Nat.card E ≤ _
  calc
    _ ≤ Nat.card (affineBasisMarks d → Fibre) := le
    _ ≤ _ := by
      rw [Nat.card_fun,Nat.card_eq_fintype_card (α:=↥(affineBasisMarks d)),Fintype.card_coe]
      have four : Nat.card Fibre=4 := by simp [Fibre,Nat.card_eq_fintype_card]
      rw [four]
      exact Nat.pow_le_pow_right (by decide) (affineBasisMarks_bound d)

#print axioms basis_agreement
#print axioms isomorphism_count
end
end Erdos722.PathTransport
