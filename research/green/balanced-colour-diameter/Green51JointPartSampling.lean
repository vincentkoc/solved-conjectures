import Green51PartialPartitionExposures

/-! # Multiplicative comparison for any collection of balanced cells -/

open scoped Pointwise

open Finset
open scoped Classical BigOperators
namespace Green51BalancedOmissions
variable {X ι : Type*} [Fintype X] [DecidableEq X] [DecidableEq ι]

theorem joint_cell_bounds (I : Finset ι) (C : ι → Finset X) (P : ι → Finset X → Prop)
    (lo hi : ι → ℝ) (pos : ∀ i∈I,0≤lo i ∧ 0≤hi i)
    (sep : ∀ i∈I,∀ j∈I,i≠j → Disjoint (C i) (C j))
    (bounds : ∀ i∈I,∀ B : Finset X,Fintype.card X-B.card≤∑ j∈I,(C j).card →
      lo i≤subset_fraction B (C i).card (P i) ∧ subset_fraction B (C i).card (P i)≤hi i) :
    (∏ i∈I,lo i) ≤ event_mean (observed C P I) ∧ event_mean (observed C P I) ≤ ∏ i∈I,hi i := by
  classical
  suffices all : ∀ (J : Finset ι), J⊆I →
      (∏ i∈J,lo i) ≤ event_mean (observed C P J) ∧ event_mean (observed C P J) ≤ ∏ i∈J,hi i by
    exact all I (Subset.rfl)
  intro J sub
  induction J using Finset.induction_on with
  | empty => simp [observed,event_mean,finite_mean_const]
  | @insert i J notmem ih =>
    have mem := sub (mem_insert_self i J)
    have sj : J⊆I := fun j hj => sub (mem_insert_of_mem hj)
    have room := unused_contains C (I:=J) (i:=i) (fun j hj => sep i mem j (sj hj) (fun eq => notmem (eq ▸ hj)))
    have step := conditional_cell_bounds (unexposed C J) (C i) room (observed C P J)
      (observed_invariant C P J) (P i) (lo i) (hi i) (fun g _ => bounds i mem _ (by
        rw [card_map]
        exact (count_used C J).trans (sum_le_sum_of_subset_of_nonneg sj (fun _ _ _ => Nat.zero_le _))))
    have e : observed C P (insert i J) = (fun g => observed C P J g ∧ P i ((C i).map g.toEmbedding)) := by
      funext g
      apply propext
      simp [observed,and_comm]
    rw [e,prod_insert notmem,prod_insert notmem]
    exact ⟨(mul_le_mul_of_nonneg_left (ih sj).1 (pos i mem).1).trans step.1,
      step.2.trans (mul_le_mul_of_nonneg_left (ih sj).2 (pos i mem).2)⟩

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.joint_cell_bounds
