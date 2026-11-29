import Erdos722RefinementDistancePacking
import Erdos722RefinementPackingConverse
import Mathlib.Data.Fintype.Perm

/-! # Bounds on families of actual block sets under all point permutations -/
namespace Erdos722.BlockRefinements.Model
open Finset Real Erdos722.RefinementPacking
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {t k m : ℕ} (M : Model V t k m)

/-- The family is a set of canonical designs. Its separation is tested against the full point permutation group. -/
def Separated (θ : ℝ) (F : Finset (Finset (Finset V))) : Prop :=
  (∀ H∈F,H.IsBlockDesign t k ∧ ∃ w : M.Word,M.blocks w=H) ∧
  ∀ H∈F,∀ K∈F,H≠K → ∀ g : Equiv.Perm V,((H∩relabel g K).card:ℝ)<θ*((M.master.card:ℝ)*M.pattern.card)

theorem finite_family {s θ : ℝ} (hs : 0≤s) (θle : θ≤1) (b : 0<M.pattern.card) (km : k≤m) :
    ∃ F,M.Separated θ F ∧
      exp ((s*θ-log (1+(exp s-1)*M.fraction))*M.master.card) ≤
        (F.card:ℝ)*(Fintype.card V).factorial := by
  classical
  obtain ⟨W,design,sep,bound⟩ := M.distance_packing hs θle b km
  have inj : Set.InjOn M.blocks W := by
    intro u hu w hw eq
    by_contra ne
    have h := sep u hu w hw ne (Equiv.refl V)
    have same : relabel (Equiv.refl V) (M.blocks w)=M.blocks w := by ext C;simp [relabel]
    rw [same,eq,inter_self,M.size,Nat.cast_mul] at h
    exact (not_lt_of_ge (mul_le_of_le_one_left (by positivity) θle)) h
  refine ⟨W.image M.blocks,⟨?_,?_⟩,?_⟩
  · intro H hH
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hH
    exact ⟨design w hw,⟨w,rfl⟩⟩
  · intro H hH K hK ne g
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hH
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hK
    exact sep u hu w hw (fun e => ne (congrArg M.blocks e)) g
  · let A := (Fintype.card (Equiv.Perm (Fin m)):ℝ)
    let B := 1+(exp s-1)*M.fraction
    have density : 0≤M.fraction := by unfold fraction;positivity
    have pb : 0<B := by dsimp [B];have := mul_nonneg (sub_nonneg.mpr (one_le_exp hs)) density;linarith
    have pa : 0<A := by dsimp [A];exact_mod_cast Fintype.card_pos
    have words : (Fintype.card M.Word:ℝ)=A^M.master.card := by simp [Word,A]
    rw [words,Fintype.card_perm] at bound
    change A^M.master.card*exp (s*(θ*M.master.card))≤(W.card:ℝ)*((Fintype.card V).factorial*(A*B)^M.master.card) at bound
    rw [mul_pow] at bound
    have cancel : exp (s*(θ*M.master.card)) ≤ W.card*(Fintype.card V).factorial*B^M.master.card := by
      apply le_of_mul_le_mul_left (a:=A^M.master.card) _ (pow_pos pa _)
      nlinarith only [bound]
    rw [card_image_of_injOn inj]
    change exp ((s*θ-log B)*M.master.card)≤_
    rw [sub_mul,exp_sub,mul_comm (log B),exp_nat_mul,exp_log pb,div_le_iff₀ (pow_pos pb _)]
    simpa only [mul_assoc] using cancel

#print axioms finite_family
end
end Erdos722.BlockRefinements.Model
