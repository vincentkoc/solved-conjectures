import Green51PeriodicRootCompletion

/-! # Counting the largest roots and their deletions -/

open scoped Pointwise

open Finset
open scoped Classical Pointwise BigOperators

namespace Green51PeriodicRoots

variable {Q H : Type*} [AddCommGroup Q] [AddCommGroup H] [Fintype Q] [Fintype H]
  [DecidableEq Q] [DecidableEq H]

theorem shadow_count (two : ∀ x : Q,x+x=0) (S : Finset Q) {M j : ℕ}
    (upper : ∀ B : Finset Q,B+B=S → B.card ≤ M) (large : 1 < M) (hj : j < Fintype.card H) :
    (level (lift (H := H) S) (M*Fintype.card H-j)).card =
      (level S M).card * (M*Fintype.card H).choose j := by
  classical
  let u := Fintype.card H
  let k := M*u-j
  let family (B : Finset Q) := (lift (H := H) B).powersetCard k
  have pad : j ≤ M*u := by
    have := Nat.mul_le_mul_right u (show 1 ≤ M by omega)
    rw [one_mul] at this
    change j < u at hj
    omega
  have size : k+j=M*u := Nat.sub_add_cancel pad
  have fixed {B : Finset Q} (hB : B ∈ level S M) {A : Finset (Q × H)} (hA : A ∈ family B) :
      A+A=lift S ∧ proj A=B := by
    obtain ⟨inc,card⟩ := mem_powersetCard.mp hA
    exact maximal_extension upper two large hj B hB A inc (by rw [card];exact size)
  have eq : level (lift (H := H) S) k = (level S M).biUnion family := by
    ext A
    constructor
    · intro h
      obtain ⟨hit,card⟩ := level_mem.mp h
      have maxB := (completion upper hj A hit (by rw [card];exact size)).1
      exact mem_biUnion.mpr ⟨proj A,maxB,mem_powersetCard.mpr ⟨subset_lift A,card⟩⟩
    · intro h
      obtain ⟨B,hB,hA⟩ := mem_biUnion.mp h
      exact level_mem.mpr ⟨(fixed hB hA).1,(mem_powersetCard.mp hA).2⟩
  have dis : (level S M : Set (Finset Q)).PairwiseDisjoint family := by
    intro B hB C hC ne
    apply disjoint_left.mpr
    intro A h1 h2
    exact ne ((fixed hB h1).2.symm.trans (fixed hC h2).2)
  have counts (B : Finset Q) (hb : B ∈ level S M) : (family B).card = (M*u).choose j := by
    rw [show (family B).card = (lift (H := H) B).card.choose k from card_powersetCard _ _,
      lift_card,(level_mem.mp hb).2]
    exact Nat.choose_symm pad
  change (level (lift (H := H) S) k).card = (level S M).card * (M*u).choose j
  rw [eq,card_biUnion dis]
  exact (sum_congr rfl counts).trans (by simp)

end Green51PeriodicRoots

#print axioms Green51PeriodicRoots.shadow_count
