import Erdos722LocalMatchingColours
import Mathlib.Data.Finset.Union

/-! # A matching partition with a reserve of unexposed points in every colour -/
namespace Erdos722.BlockRefinements
open Finset
noncomputable section

theorem bipartition_with_cap {B : Type*} [DecidableEq B] (S : Finset B) {w : ℕ}
    (cap : S.card≤2*w) : ∃ L⊆S,L.card≤w ∧ (S \ L).card≤w := by
  by_cases small : S.card≤w
  · exact ⟨S,subset_refl _,small,by simp⟩
  obtain ⟨L,sub,count⟩ := exists_subset_card_eq (le_of_not_ge small)
  refine ⟨L,sub,count.le,?_⟩
  rw [card_sdiff_of_subset sub,count]
  omega

/-- Splitting a colour in two preserves disjointness and bounds the size of each matching. -/
theorem trimmed_matching_colours {X : Type*} [Fintype X] [DecidableEq X]
    (D : Finset (Finset X)) {k r w : ℕ} (pk : 0<k) (uniform : ∀ A∈D,A.card=k)
    (rep : ∀ x,(D.filter fun B => x∈B).card≤r) (half : Fintype.card X/k≤2*w) :
    ∃ c : Finset X → Fin (k*r+1) × Bool,∀ a,
      let S := D.filter fun B => c B=a
      S.card≤w ∧ (S:Set (Finset X)).PairwiseDisjoint id := by
  classical
  obtain ⟨colour,matching⟩ := matching_colours D uniform rep
  let rows (i : Fin (k*r+1)) := D.filter fun B => colour B=i
  have fits (i : Fin (k*r+1)) : (rows i).card≤2*w := by
    have bound := card_le_univ ((rows i).biUnion id)
    rw [card_biUnion (matching i)] at bound
    have eq : ∑ B∈rows i,(id B).card=(rows i).card*k := by
      calc _ = ∑ _B∈rows i,k := sum_congr rfl fun B hB => uniform B (mem_filter.mp hB).1
           _ = _ := by simp
    rw [eq] at bound
    exact ((Nat.le_div_iff_mul_le pk).mpr bound).trans half
  choose left sub lc rc using fun i => bipartition_with_cap (rows i) (fits i)
  let c (B : Finset X) := (colour B,decide (B∈left (colour B)))
  refine ⟨c,?_⟩
  rintro ⟨i,side⟩
  let S := D.filter fun B => c B=(i,side)
  have coord (B : Finset X) (hb : B∈S) : colour B=i ∧ decide (B∈left (colour B))=side :=
    Prod.mk.inj (mem_filter.mp hb).2
  have subrow : S⊆rows i := fun B hb => mem_filter.mpr ⟨(mem_filter.mp hb).1,(coord B hb).1⟩
  refine ⟨?_,?_⟩
  · cases side
    · apply (card_le_card ?_).trans (rc i)
      intro B hb
      refine mem_sdiff.mpr ⟨subrow hb,?_⟩
      have e := (coord B hb).2
      rw [(coord B hb).1] at e
      exact of_decide_eq_false e
    · apply (card_le_card ?_).trans (lc i)
      intro B hb
      have e := (coord B hb).2
      rw [(coord B hb).1] at e
      exact of_decide_eq_true e
  · intro A hA B hB ne
    exact matching i (subrow hA) (subrow hB) ne

#print axioms trimmed_matching_colours
end
end Erdos722.BlockRefinements
