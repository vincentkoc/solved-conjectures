import Green51TwoBitExpansion

/-! # Extending a prescribed family by rows with many fresh points -/

open scoped Pointwise

open Finset
open scoped Classical
namespace Green51HigherCircuitCovers

variable {V I : Type*} [DecidableEq V] [DecidableEq I]

theorem extend_rows (C : Finset V) (D B : Finset I) (S : I → Finset V) (k : ℕ) (bd : B⊆D) :
    ∃ X⊆D,B⊆X ∧ (B.biUnion S).card+(k+1)*X.card≤(X.biUnion S).card+(k+1)*B.card ∧
      ∀ i∈D,(S i∩(C\X.biUnion S)).card≤ k := by
  classical
  let choices := D.powerset.filter (fun X => B⊆X ∧ (B.biUnion S).card+(k+1)*X.card≤(X.biUnion S).card+(k+1)*B.card)
  have base : B∈choices := mem_filter.mpr ⟨mem_powerset.mpr bd,Subset.rfl,le_rfl⟩
  obtain ⟨X,hx,maximum⟩ := exists_max_image choices card ⟨B,base⟩
  obtain ⟨xd,bx,pay⟩ := mem_filter.mp hx
  refine ⟨X,mem_powerset.mp xd,bx,pay,?_⟩
  intro i id
  let R := X.biUnion S
  let H := S i∩(C\R)
  by_contra! big
  have sep : Disjoint R H := disjoint_left.mpr (fun _ hr hh => (mem_sdiff.mp (mem_inter.mp hh).2).2 hr)
  have fresh : i∉X := by
    intro ix
    have empty : H=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      exact disjoint_left.mp sep (mem_biUnion.mpr ⟨i,ix,(mem_inter.mp ha).1⟩) ha
    change k< H.card at big
    rw [empty,card_empty] at big
    omega
  have incl : R∪H⊆(insert i X).biUnion S := by
    rw [biUnion_insert]
    exact union_subset subset_union_right (inter_subset_left.trans subset_union_left)
  have more := card_le_card incl
  rw [card_union_of_disjoint sep] at more
  have candidate : insert i X∈choices := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset id (mem_powerset.mp xd)),bx.trans (subset_insert _ _),?_⟩
    rw [card_insert_of_notMem fresh,Nat.mul_add,Nat.mul_one]
    change (B.biUnion S).card+(k+1)*X.card≤ R.card+(k+1)*B.card at pay
    change k< H.card at big
    omega
  have cap := maximum _ candidate
  rw [card_insert_of_notMem fresh] at cap
  omega

end Green51HigherCircuitCovers

#print axioms Green51HigherCircuitCovers.extend_rows
