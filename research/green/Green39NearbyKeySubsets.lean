import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Counting size-budget subsets containing a nearby pair of keys -/

open Finset
open scoped Classical

namespace Green39NearbyKeySubsets

variable {I E : Type*} [Fintype I] [DecidableEq I]

theorem count (edges : Finset E) (left right : E → I)
    (different : ∀ e∈edges, left e ≠ right e) (j : ℕ) :
    (((univ : Finset I).powersetCard j).filter (fun S =>
        ∃ e∈edges, left e∈S ∧ right e∈S)).card ≤
      edges.card * (Fintype.card I-2).choose (j-2) := by
  classical
  let C := (univ : Finset I).powersetCard j
  let both := fun e => C.filter (fun S => ({left e,right e}:Finset I)⊆S)
  have covers : C.filter (fun S => ∃ e∈edges,left e∈S ∧ right e∈S) ⊆ edges.biUnion both := by
    intro S h
    obtain ⟨mem,e,inside,l,r⟩ := mem_filter.mp h
    exact mem_biUnion.mpr ⟨e,inside,mem_filter.mpr ⟨mem,insert_subset_iff.mpr ⟨l,singleton_subset_iff.mpr r⟩⟩⟩
  have one (e : E) (he : e∈edges) : (both e).card ≤ (Fintype.card I-2).choose (j-2) := by
    let Q : Finset I := {left e,right e}
    have size : Q.card=2 := by simp [Q,different e he]
    by_cases room : 2 ≤ j
    · change (C.filter (Q ⊆ ·)).card ≤ _
      rw [show (C.filter (Q ⊆ ·)).card=(univ.card-Q.card).choose (j-Q.card) from
        card_filter_powersetCard_subset Q univ j (subset_univ _) (size ▸ room), size, card_univ]
    · have empty : both e=∅ := by
        refine eq_empty_iff_forall_notMem.mpr ?_
        intro S hS
        obtain ⟨inC,inc⟩ := mem_filter.mp hS
        have bound : Q.card ≤ S.card := card_le_card inc
        have sz := (mem_powersetCard.mp inC).2
        omega
      simp [empty]
  calc
    _ ≤ (edges.biUnion both).card := card_le_card covers
    _ ≤ ∑ e ∈ edges, (both e).card := card_biUnion_le
    _ ≤ ∑ _e ∈ edges, (Fintype.card I-2).choose (j-2) := sum_le_sum one
    _ = _ := by simp

#print axioms count

end Green39NearbyKeySubsets
