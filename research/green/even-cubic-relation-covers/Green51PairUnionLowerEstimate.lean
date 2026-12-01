import Mathlib

/-! # a union estimate using individual sizes and pairwise overlap -/

open scoped Pointwise

open Finset
open scoped Classical

namespace Green51EvenRelationCovers

theorem pair_union_bound {A J : Type*} [DecidableEq A] (D : Finset J) (E : J → Finset A)
    (L B : ℕ) (single : ∀ i ∈ D,L ≤ (E i).card)
    (pair : ∀ i ∈ D,∀ j ∈ D,i ≠ j → (E i ∩ E j).card ≤ B) :
    D.card*L ≤ (D.biUnion E).card + D.card.choose 2*B := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | @insert i D hi ih =>
    have ih' := ih (fun j hj => single j (mem_insert_of_mem hj))
      (fun j hj r hr => pair j (mem_insert_of_mem hj) r (mem_insert_of_mem hr))
    have cover : E i ∩ D.biUnion E ⊆ D.biUnion (fun j => E i ∩ E j) := by
      intro a ha
      obtain ⟨ii,j,hj,jj⟩ := (mem_inter.mp ha).imp_right mem_biUnion.mp
      exact mem_biUnion.mpr ⟨j,hj,mem_inter.mpr ⟨ii,jj⟩⟩
    have overlap : (E i ∩ D.biUnion E).card ≤ D.card*B := calc
      _ ≤ _ := card_le_card cover
      _ ≤ _ := card_biUnion_le ..
      _ ≤ ∑ _ ∈ D,B := sum_le_sum (fun j hj => pair i (mem_insert_self ..) j
        (mem_insert_of_mem hj) (fun eq => hi (eq ▸ hj)))
      _ = _ := by simp
    have split := card_union_add_card_inter (E i) (D.biUnion E)
    have first := single i (mem_insert_self ..)
    rw [card_insert_of_notMem hi,biUnion_insert,Nat.choose_succ_succ, Nat.choose_one_right,add_mul,add_mul]
    norm_num1 at *
    omega

end Green51EvenRelationCovers

#print axioms Green51EvenRelationCovers.pair_union_bound
