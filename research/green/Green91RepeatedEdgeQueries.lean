import Green91AdaptiveQueryCylinder

/-! # Remove repeated and already determined edge queries -/

open Finset Green91FairTranscriptBudget Green91AdaptiveQueryCylinder

namespace Green91RepeatedEdgeQueries

variable {E O : Type*} [DecidableEq E]

def prune : Tree E O → Finset E → Finset E → Tree E O
  | .leaf o, _, _ => .leaf o
  | .ask e no yes, u, p =>
    if e ∈ u then .ask e (prune no (u.erase e) p) (prune yes (u.erase e) (insert e p))
    else if e ∈ p then prune yes u p else prune no u p

theorem pruned_fresh (T : Tree E O) (u p : Finset E) : fresh (prune T u p) u := by
  induction T generalizing u p with
  | leaf => trivial
  | ask e no yes hn hy =>
    by_cases he : e ∈ u
    · simpa only [prune,if_pos he,fresh] using And.intro he ⟨hn _ _,hy _ _⟩
    · by_cases hp : e ∈ p <;> simp [prune,he,hp,hn,hy]

theorem depth_le (T : Tree E O) (u p : Finset E) : depth (prune T u p) ≤ depth T := by
  induction T generalizing u p with
  | leaf => rfl
  | ask e no yes hn hy =>
    by_cases he : e ∈ u
    · simp only [prune,if_pos he,depth]
      exact Nat.add_le_add_right (max_le_max (hn _ _) (hy _ _)) _
    · by_cases hp : e ∈ p
      · simp only [prune,if_neg he,if_pos hp,depth]
        have := hy u p;omega
      · simp only [prune,if_neg he,if_neg hp,depth]
        have := hn u p;omega

theorem same_output (T : Tree E O) (u p A : Finset E) (hp : p ⊆ A) (ha : A ⊆ u ∪ p)
    (h h' : List (E × Bool)) : (run A (prune T u p) h).2 = (run A T h').2 := by
  induction T generalizing u p h h' with
  | leaf => rfl
  | ask e no yes hn hy =>
    by_cases he : e ∈ u
    · by_cases hit : e ∈ A
      · simp only [prune,if_pos he,run,if_pos hit]
        apply hy
        · exact Finset.insert_subset hit hp
        · intro x hx
          rcases mem_union.1 (ha hx) with hu|hp'
          · by_cases hxe : x=e
            · exact mem_union_right _ (mem_insert.2 (Or.inl hxe))
            · exact mem_union_left _ (mem_erase.2 ⟨hxe,hu⟩)
          · exact mem_union_right _ (mem_insert_of_mem hp')
      · simp only [prune,if_pos he,run,if_neg hit]
        apply hn _ _ hp
        intro x hx
        rcases mem_union.1 (ha hx) with hu|hp'
        · have hxe : x≠e := fun h => hit (h ▸ hx)
          exact mem_union_left _ (mem_erase.2 ⟨hxe,hu⟩)
        · exact mem_union_right _ hp'
    · by_cases hit : e ∈ p
      · simpa only [prune,if_neg he,if_pos hit,run,if_pos (hp hit)] using
          hy u p hp ha h ((e,true)::h')
      · have miss : e ∉ A := fun H => (mem_union.1 (ha H)).elim he hit
        simpa only [prune,if_neg he,if_neg hit,run,if_neg miss] using
          hn u p hp ha h ((e,false)::h')

#print axioms same_output
#print axioms depth_le
end Green91RepeatedEdgeQueries
