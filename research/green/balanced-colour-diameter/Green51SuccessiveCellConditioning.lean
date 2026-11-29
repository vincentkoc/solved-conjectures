import Green51ShuffledSampleLaw

/-! # Conditional probability bounds without independence of balanced cells -/

open scoped Pointwise

open Finset Green51PartitionFailure
open scoped Classical
namespace Green51BalancedOmissions
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem conditional_cell_mean (R C : Finset X) (sub : C⊆R)
    (prior : Equiv.Perm X → Prop) (keep : ∀ g h,prior (g*residual_shuffle R h) ↔ prior g)
    (P : Finset X → Prop) :
    event_mean (fun g : Equiv.Perm X => prior g ∧ P (C.map g.toEmbedding)) =
      finite_mean (fun g : Equiv.Perm X => if prior g then
        subset_fraction (R.map g.toEmbedding) C.card P else 0) := by
  classical
  let f := fun g : Equiv.Perm X => if prior g ∧ P (C.map g.toEmbedding) then (1:ℝ) else 0
  have link : event_mean (fun g : Equiv.Perm X => prior g ∧ P (C.map g.toEmbedding))=finite_mean f := by
    unfold event_mean
    congr 1
    funext g
    by_cases h : prior g ∧ P (C.map g.toEmbedding) <;> simp [f,h]
  rw [link]
  rw [←finite_mean_shuffles (residual_shuffle R) f]
  congr 1
  funext g
  by_cases bg : prior g
  · simp only [f,keep,bg,true_and,if_true]
    exact residual_sample R C sub g P
  · simp only [f,keep,bg,false_and,if_false,finite_mean_const]

theorem conditional_cell_bounds (R C : Finset X) (sub : C⊆R)
    (prior : Equiv.Perm X → Prop) (keep : ∀ g h,prior (g*residual_shuffle R h) ↔ prior g)
    (P : Finset X → Prop) (lo hi : ℝ) (bounds : ∀ g : Equiv.Perm X, prior g →
      lo ≤ subset_fraction (R.map g.toEmbedding) C.card P ∧
      subset_fraction (R.map g.toEmbedding) C.card P ≤ hi) :
    lo*event_mean prior ≤ event_mean (fun g : Equiv.Perm X => prior g ∧ P (C.map g.toEmbedding)) ∧
      event_mean (fun g : Equiv.Perm X => prior g ∧ P (C.map g.toEmbedding)) ≤ hi*event_mean prior := by
  classical
  rw [conditional_cell_mean R C sub prior keep P]
  simp only [event_mean,←finite_mean_mul]
  constructor
  · apply finite_mean_mono
    intro g
    by_cases b : prior g
    · simpa [b] using (bounds g b).1
    · simp [b]
  · apply finite_mean_mono
    intro g
    by_cases b : prior g
    · simpa [b] using (bounds g b).2
    · simp [b]

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.conditional_cell_mean
#print axioms Green51BalancedOmissions.conditional_cell_bounds
