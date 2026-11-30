import Green51PairCoverRealization

/-! # Realizing every pair after fixing a common set of circuit coordinates -/

open scoped Pointwise

open Finset Green51BoundaryRank
open scoped Classical
namespace Green51HigherCircuitCovers

variable {V E I : Type*} [DecidableEq V] [DecidableEq E] [DecidableEq I]

theorem anchored_rows (C W H : Finset V) (Z : Finset E) (S : I → Finset V) (A : I → Finset E)
    (k : ℕ) (hw : H⊆W) (wc : W⊆C) (hc : H.card+2=k)
    (cover : ∀ P⊆C,P.card=k → ∃ i,P⊆S i) (small : ∀ i,(S i∩W).card≤ k) :
    ∃ Q : (↑(W\H) : Type _) → (↑(W\H) : Type _) → Word Z.card,(∀ i j,Q i j=Q j i) ∧
      ∀ i j,i≠j → ∃ u,restricted (W\H) (S u)={i,j} ∧ coded Z (A u)=Q i j := by
  classical
  let U := W\H
  let J := {i : I // H⊆S i}
  have sep : Disjoint H U := disjoint_left.mpr (fun _ h u => (mem_sdiff.mp u).2 h)
  have pair : ∀ P⊆U,P.card=2 → ∃ i : J,P⊆S i.val := by
    intro P pu two
    have dis := sep.mono_right pu
    have size : (H∪P).card=k := by rw [card_union_of_disjoint dis,two,hc]
    obtain ⟨i,inc⟩ := cover (H∪P) (union_subset (hw.trans wc) (pu.trans (sdiff_subset.trans wc))) size
    exact ⟨⟨i,subset_union_left.trans inc⟩,subset_union_right.trans inc⟩
  have clean (i : J) : (S i.val∩U).card≤2 := by
    have dis := sep.mono_right (show S i.val∩U⊆U from inter_subset_right)
    have inc : H∪(S i.val∩U)⊆S i.val∩W :=
      union_subset (subset_inter i.property hw) (subset_inter inter_subset_left (inter_subset_right.trans sdiff_subset))
    have count := (card_le_card inc).trans (small _)
    rw [card_union_of_disjoint dis] at count
    omega
  obtain ⟨Q,sym,edge⟩ := clean_rows U U Z (fun i : J => S i.val) (fun i : J => A i.val) Subset.rfl pair clean
  refine ⟨Q,sym,?_⟩
  intro i j ij
  obtain ⟨u,h,z⟩ := edge i j ij
  exact ⟨u.val,h,z⟩

end Green51HigherCircuitCovers

#print axioms Green51HigherCircuitCovers.anchored_rows
