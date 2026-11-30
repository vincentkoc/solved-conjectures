import Green51TwoBitExpansion

/-! # Removing whole rows to preserve every remaining coordinate -/

open scoped Pointwise

open Finset
open scoped Classical
namespace Green51BoundaryRank

variable {V I : Type*} [DecidableEq V] [DecidableEq I]

theorem whole_rows (C : Finset V) (D : Finset I) (S : I → Finset V) :
    ∃ X⊆D,3*X.card≤(X.biUnion S).card ∧ ∀ i∈D,(S i ∩ (C\X.biUnion S)).card≤2 := by
  classical
  let choices := D.powerset.filter (fun X => 3*X.card≤(X.biUnion S).card)
  have initial : ∅∈choices := by simp [choices]
  obtain ⟨X,hx,maximum⟩ := exists_max_image choices card ⟨∅,initial⟩
  obtain ⟨xd,pay⟩ := mem_filter.mp hx
  refine ⟨X,mem_powerset.mp xd,pay,?_⟩
  intro i id
  let R := X.biUnion S
  let H := S i ∩ (C\R)
  by_contra! big
  have sep : Disjoint R H := disjoint_left.mpr (fun _ hr hh => (mem_sdiff.mp (mem_inter.mp hh).2).2 hr)
  have fresh : i∉X := by
    intro ix
    have empty : H=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      exact disjoint_left.mp sep (mem_biUnion.mpr ⟨i,ix,(mem_inter.mp ha).1⟩) ha
    change 2< H.card at big
    rw [empty,card_empty] at big
    omega
  have incl : R∪H ⊆ (insert i X).biUnion S := by
    rw [biUnion_insert]
    exact union_subset subset_union_right (inter_subset_left.trans subset_union_left)
  have more := card_le_card incl
  rw [card_union_of_disjoint sep] at more
  have candidate : insert i X∈choices := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset id (mem_powerset.mp xd)),?_⟩
    rw [card_insert_of_notMem fresh]
    change 3*X.card≤ R.card at pay
    change 2< H.card at big
    omega
  have cap := maximum _ candidate
  rw [card_insert_of_notMem fresh] at cap
  omega

end Green51BoundaryRank

#print axioms Green51BoundaryRank.whole_rows
