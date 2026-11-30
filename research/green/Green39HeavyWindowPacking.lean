import Mathlib

/-! # A short description of all heavily occupied windows -/

open Finset
open scoped Classical

namespace Green39HeavyWindowPacking

/-- A maximal disjoint subfamily meets each nonempty member of the original family. -/
theorem packing {I X : Type*} [DecidableEq I] [DecidableEq X] (F : Finset I)
    (row : I → Finset X) (occupied : ∀ i∈F, (row i).Nonempty) :
    ∃ S ⊆ F, (S : Set I).PairwiseDisjoint row ∧
      ∀ i∈F, ∃ j∈S, ¬Disjoint (row i) (row j) := by
  classical
  let P : Finset (Finset I) := F.powerset.filter fun (S : Finset I) => (S : Set I).PairwiseDisjoint row
  have empty : (∅ : Finset I) ∈ P := by simp [P]
  obtain ⟨S,hS,maximum⟩ := P.exists_max_image Finset.card ⟨_,empty⟩
  obtain ⟨sub,sep⟩ := mem_filter.mp hS
  refine ⟨S,mem_powerset.mp sub,sep,?_⟩
  intro i hi
  by_contra! apart
  have outside : i ∉ S := by
    intro h
    exact (occupied i hi).ne_empty ((disjoint_self_iff_empty _).mp (apart i h))
  have enlarged : insert i S ∈ P := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset hi (mem_powerset.mp sub)),?_⟩
    rw [coe_insert]
    exact Set.pairwiseDisjoint_insert.mpr ⟨sep,fun j hj _ => apart j hj⟩
  have cmp := maximum _ enlarged
  rw [card_insert_of_notMem outside] at cmp
  omega

/-- Each selected window consumes a disjoint quota from the same finite budget. -/
theorem cost {I X : Type*} [DecidableEq X] (S : Finset I) (row : I → Finset X)
    (T : Finset X) (r w : ℕ) (sep : (S : Set I).PairwiseDisjoint row)
    (quota : ∀ i∈S, w ≤ r*(T ∩ row i).card) : S.card*w ≤ r*T.card := by
  classical
  have dis : (S : Set I).PairwiseDisjoint (fun i => T ∩ row i) := by
    intro i hi j hj ne
    exact (sep hi hj ne).mono inter_subset_right inter_subset_right
  have sub : S.biUnion (fun i => T ∩ row i) ⊆ T := by
    intro x hx
    obtain ⟨i,_,hs⟩ := mem_biUnion.mp hx
    exact (mem_inter.mp hs).1
  calc
    _ = ∑ _i∈S, w := by simp
    _ ≤ ∑ i∈S, r*(T ∩ row i).card := sum_le_sum quota
    _ = r*(S.biUnion (fun i => T ∩ row i)).card := by rw [card_biUnion dis,mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card sub)

theorem certificate {I X : Type*} [DecidableEq I] [DecidableEq X] (F : Finset I)
    (row : I → Finset X) (T : Finset X) (r : ℕ) {w : ℕ} (wp : 0<w) :
    ∃ S ⊆ F, S.card*w ≤ r*T.card ∧
      ∀ i∈F, w ≤ r*(T ∩ row i).card → ∃ j∈S, ¬Disjoint (row i) (row j) := by
  classical
  let D := F.filter fun i => w ≤ r*(T ∩ row i).card
  have nz : ∀ i∈D, (row i).Nonempty := by
    intro i hi
    have q := (mem_filter.mp hi).2
    by_contra! no
    rw [no,inter_empty,card_empty,mul_zero] at q
    omega
  obtain ⟨S,sub,sep,meet⟩ := packing D row nz
  exact ⟨S,sub.trans (filter_subset ..),
    cost S row T r w sep (fun i hi => (mem_filter.mp (sub hi)).2),
    fun i hi q => meet i (mem_filter.mpr ⟨hi,q⟩)⟩

#print axioms packing
#print axioms cost
#print axioms certificate

end Green39HeavyWindowPacking
