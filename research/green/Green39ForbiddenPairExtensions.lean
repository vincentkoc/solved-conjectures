import Green39AffineSliceExtensions

/-! # Uniform subsets avoiding loops and bounded-degree pairs -/

open Finset Green39SliceExtensions
open scoped Classical

namespace Green39ForbiddenPairExtensions

variable {G : Type*} [Fintype G]

def safe (L : Finset G) (N : G → Finset G) (S : Finset G) : Prop :=
  Disjoint S L ∧ ∀ a ∈ S, ∀ b ∈ S, a≠b → b∉N a

theorem count_avoiding (L : Finset G) (N : G → Finset G) (D j : ℕ)
    (symm : ∀ a b, b ∈ N a ↔ a ∈ N b) (deg : ∀ a, (N a).card ≤ D) :
    (good (safe L N) j).card * (Fintype.card G-j-L.card-j*D) ≤
      (good (safe L N) (j+1)).card*(j+1) := by
  classical
  apply count_step
  intro S goodS
  obtain ⟨ord,hL,hN⟩ := mem_good.mp goodS
  let bad := (S ∪ L) ∪ (S.biUnion N)
  have near : (S.biUnion N).card ≤ j*D := calc
    _ ≤ ∑ a ∈ S, (N a).card := card_biUnion_le
    _ ≤ ∑ _a ∈ S, D := sum_le_sum fun a _ => deg a
    _ = _ := by simp [ord]
  have size : bad.card ≤ j+L.card+j*D := by
    exact (card_union_le ..).trans (add_le_add ((card_union_le ..).trans_eq (by rw [ord])) near)
  have incl : badᶜ ⊆ extend (safe L N) S := by
    intro x hx
    have xnot : x∉S ∧ x∉L ∧ ∀ a ∈ S, x∉N a := by
      simpa [bad,not_or,and_assoc] using hx
    obtain ⟨out,loop,apart⟩ := xnot
    refine mem_extend.mpr ⟨out,Finset.disjoint_left.mpr ?_,?_⟩
    · intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · exact loop
      · exact (Finset.disjoint_left.mp hL) ha
    · intro a ha b hb ab
      rcases mem_insert.mp ha with ax|aS
      · subst a
        rcases mem_insert.mp hb with bx|bS
        · exact (ab bx.symm).elim
        · exact fun bad => apart b bS ((symm _ _).mp bad)
      · rcases mem_insert.mp hb with bx|bS
        · subst b
          exact apart a aS
        · exact hN a aS b bS ab
  apply le_trans _ (card_le_card incl)
  rw [card_compl]
  omega

#print axioms count_avoiding

end Green39ForbiddenPairExtensions
