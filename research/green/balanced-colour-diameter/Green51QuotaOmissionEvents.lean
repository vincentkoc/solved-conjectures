import Green51SuccessiveCellConditioning
import Green51UniformBalancedColourings

/-! # Events in uniform words with exact prescribed colour counts -/

open scoped Pointwise

open Finset Green51PartitionFailure
open scoped Classical
namespace Green51BalancedOmissions
variable {X : Type*} [Fintype X] [DecidableEq X] {L : ℕ}

noncomputable def quota_frequency (f : X → Fin L) (R : (X → Fin L) → Prop) : ℝ :=
  (((quota_words f).filter R).card:ℝ)/(quota_words f).card

theorem quota_mean (f : X → Fin L) (R : (X → Fin L) → Prop) :
    event_mean (fun e : Equiv.Perm X => R (f ∘ e)) = quota_frequency f R := by
  classical
  let s := (univ.filter (fun e : Equiv.Perm X => f ∘ e=f)).card
  have pos : 0<s := card_pos.mpr ⟨Equiv.refl _,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have den : Fintype.card (Equiv.Perm X) = (quota_words f).card*s := by
    simpa [s] using word_table f (fun _ => True)
  have top := word_table f R
  unfold event_mean finite_mean quota_frequency
  rw [←Finset.sum_filter]
  simp only [sum_const,nsmul_eq_mul,mul_one,den,top,Nat.cast_mul]
  exact mul_div_mul_right _ _ (by exact_mod_cast pos.ne' : (s:ℝ)≠0)

theorem image_word_law (f : X → Fin L) (P : (Fin L → Finset X) → Prop) :
    event_mean (fun g : Equiv.Perm X => P (fun i => (word_cell f i).map g.toEmbedding)) =
      quota_frequency f (fun w => P (word_cell w)) := by
  let R := fun g : Equiv.Perm X => P (fun i => (word_cell f i).map g.toEmbedding)
  have inv : event_mean (fun g : Equiv.Perm X => R g.symm)=event_mean R :=
    finite_mean_equiv (Equiv.inv (Equiv.Perm X)) (fun g => if R g then 1 else 0)
  change event_mean R=_
  rw [←inv]
  simp only [R,shuffle_word_cell]
  exact quota_mean f (fun w => P (word_cell w))

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.quota_frequency
#print axioms Green51BalancedOmissions.quota_mean
#print axioms Green51BalancedOmissions.image_word_law
