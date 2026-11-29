import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Green51TightCircuitFamilies

/-! # Removing rows that contain three residual coordinates -/

open Finset
open scoped Classical
namespace Green51SixBlocks
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- Remove disjoint triples until each row meets the residual set in at most two points. -/
theorem isolate_triples (B : Finset α) (D : Finset ι) (S : ι → Finset α) :
    ∃ W ⊆ B, ∃ X ⊆ D, (B \ W) ⊆ X.biUnion S ∧ 3 * X.card ≤ (B \ W).card ∧
      ∀ x ∈ D, (S x ∩ W).card ≤ 2 := by
  classical
  induction B using Finset.strongInduction with
  | H B ih =>
    by_cases sparse : ∀ x ∈ D, (S x ∩ B).card ≤ 2
    · exact ⟨B, Subset.rfl, ∅, empty_subset _, by simp, by simp, sparse⟩
    push Not at sparse
    obtain ⟨x, xd, many⟩ := sparse
    obtain ⟨P, ps, two⟩ := exists_subset_card_eq (show 3 ≤ (S x ∩ B).card by omega)
    let R := B \ P
    have pb : P ⊆ B := ps.trans inter_subset_right
    have rb : R ⊆ B := sdiff_subset
    have cut : R.card + 3 = B.card := two ▸ card_sdiff_add_card_eq_card pb
    have less : R ⊂ B := Finset.ssubset_iff_subset_ne.mpr ⟨rb, fun eq => by rw [eq] at cut; omega⟩
    obtain ⟨W, wr, X, sub, covered, budget, single⟩ := ih R less
    have wb := wr.trans rb
    have count : (B \ W).card = (R \ W).card + 3 := by
      have l := card_sdiff_add_card_eq_card wb
      have r := card_sdiff_add_card_eq_card wr
      omega
    refine ⟨W, wb, insert x X, insert_subset xd sub, ?_, ?_, single⟩
    · intro a ha
      obtain ⟨ab, aw⟩ := mem_sdiff.mp ha
      by_cases ap : a ∈ P
      · exact mem_biUnion.mpr ⟨x, mem_insert_self _ _, (mem_inter.mp (ps ap)).1⟩
      · obtain ⟨j, jx, aj⟩ := mem_biUnion.mp (covered (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ab, ap⟩, aw⟩))
        exact mem_biUnion.mpr ⟨j, mem_insert_of_mem jx, aj⟩
    · have := card_insert_le x X
      omega

/-- Pair coverage and a union bound force a large residual set containing no whole row triple. -/
theorem clean_triples [Fintype ι] (C : Finset α) (S : ι → Finset α) (e : ℕ)
    (pair : ∀ P ⊆ C, P.card=2 → ∃ i, P ⊆ S i)
    (bound : ∀ X : Finset ι, (X.biUnion S).card ≤ X.card + e) :
    ∃ W ⊆ C, 4 * C.card ≤ W.card + 6 * e + 6 ∧ ∀ i, (S i ∩ W).card ≤ 2 := by
  classical
  obtain ⟨W, wc, X, _, cx, small, clean⟩ := isolate_triples C univ S
  obtain ⟨B, bw, bc⟩ := exists_subset_card_eq (show 2 * (W.card / 2) ≤ W.card by omega)
  have ev : Even B.card := ⟨W.card / 2, by omega⟩
  obtain ⟨Y, ys, cy⟩ := Green51CircuitBoundary.cover_even C S pair B (bw.trans wc) ev
  have sub : (C \ W) ∪ B ⊆ (X ∪ Y).biUnion S := by
    rw [union_biUnion]
    exact union_subset_union cx cy
  have disj : Disjoint (C \ W) B := disjoint_left.mpr (fun z hz hb => (mem_sdiff.mp hz).2 (bw hb))
  have budget := (card_le_card sub).trans (bound (X ∪ Y))
  rw [card_union_of_disjoint disj] at budget
  have count := card_sdiff_add_card_eq_card wc
  have add := card_union_le X Y
  exact ⟨W, wc, by omega, fun i => clean i (mem_univ i)⟩

end Green51SixBlocks
#print axioms Green51SixBlocks.isolate_triples
#print axioms Green51SixBlocks.clean_triples
