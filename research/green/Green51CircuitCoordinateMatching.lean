import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Group.Even

/-! # Disjoint pairs and separated circuit coordinates -/

open Finset
open scoped Classical
namespace Green51CircuitMatching
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- Remove disjoint pairs that occur together in a row until every remaining row has at most one point. -/
theorem isolate (B : Finset α) (D : Finset ι) (S : ι → Finset α) :
    ∃ W ⊆ B, ∃ X ⊆ D, (B \ W) ⊆ X.biUnion S ∧ 2 * X.card ≤ (B \ W).card ∧
      Even (B \ W).card ∧ ∀ x ∈ D, (S x ∩ W).card ≤ 1 := by
  classical
  induction B using Finset.strongInduction with
  | H B ih =>
    by_cases sparse : ∀ x ∈ D, (S x ∩ B).card ≤ 1
    · exact ⟨B, Subset.rfl, ∅, empty_subset _, by simp, by simp, by simp, sparse⟩
    push Not at sparse
    obtain ⟨x, xd, many⟩ := sparse
    obtain ⟨P, ps, two⟩ := exists_subset_card_eq (show 2 ≤ (S x ∩ B).card by omega)
    let R := B \ P
    have pb : P ⊆ B := ps.trans inter_subset_right
    have rb : R ⊆ B := sdiff_subset
    have cut : R.card + 2 = B.card := two ▸ card_sdiff_add_card_eq_card pb
    have less : R ⊂ B := Finset.ssubset_iff_subset_ne.mpr ⟨rb, fun eq => by rw [eq] at cut; omega⟩
    obtain ⟨W, wr, X, sub, covered, budget, even, single⟩ := ih R less
    have wb := wr.trans rb
    have count : (B \ W).card = (R \ W).card + 2 := by
      have l := card_sdiff_add_card_eq_card wb
      have r := card_sdiff_add_card_eq_card wr
      omega
    refine ⟨W, wb, insert x X, insert_subset xd sub, ?_, ?_, ?_, single⟩
    · intro a ha
      obtain ⟨ab, aw⟩ := mem_sdiff.mp ha
      by_cases ap : a ∈ P
      · exact mem_biUnion.mpr ⟨x, mem_insert_self _ _, (mem_inter.mp (ps ap)).1⟩
      · obtain ⟨j, jx, aj⟩ := mem_biUnion.mp (covered (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ab, ap⟩, aw⟩))
        exact mem_biUnion.mpr ⟨j, mem_insert_of_mem jx, aj⟩
    · have := card_insert_le x X
      omega
    · rw [count]; exact even.add ⟨1, rfl⟩

/-- A uniform union budget bounds the size of a vertex cover for pairs that occur together. -/
theorem separated_coordinates (B : Finset α) (D : Finset ι) (S : ι → Finset α) (e : ℕ)
    (bound : ∀ X ⊆ D, (X.biUnion S).card ≤ X.card + e) :
    ∃ W ⊆ B, B.card ≤ W.card + 2 * e ∧ Even (B \ W).card ∧ ∀ x ∈ D, (S x ∩ W).card ≤ 1 := by
  obtain ⟨W, wb, X, sub, covered, budget, even, single⟩ := isolate B D S
  have count := card_sdiff_add_card_eq_card wb
  have upper := (card_le_card covered).trans (bound X sub)
  exact ⟨W, wb, by omega, even, single⟩

end Green51CircuitMatching
#print axioms Green51CircuitMatching.isolate
#print axioms Green51CircuitMatching.separated_coordinates
