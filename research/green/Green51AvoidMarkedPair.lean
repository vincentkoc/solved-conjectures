import Green51OddCircuitSlices

/-! # Counting pairs missed by a finite family of small supports -/

open Finset
open scoped Classical
namespace Green51CircuitContraction

/-- Count the unordered pairs used by a family of small supports to find an unused pair. -/
theorem avoid_marked_pair {α β : Type*} [DecidableEq α] [DecidableEq β] (B : Finset α) (E : Finset β)
    (S : β → Finset α) (k : ℕ) (size : ∀ x ∈ E, (S x).card ≤ k)
    (room : E.card * k.choose 2 < B.card.choose 2) :
    ∃ i ∈ B, ∃ j ∈ B, i ≠ j ∧ ∀ x ∈ E, i ∉ S x ∨ j ∉ S x := by
  classical
  let U := E.biUnion fun x => (S x).powersetCard 2
  have bound : U.card ≤ E.card * k.choose 2 := calc
    _ ≤ ∑ x ∈ E, ((S x).powersetCard 2).card := card_biUnion_le
    _ ≤ ∑ _x ∈ E, k.choose 2 := sum_le_sum fun x hx => by rw [card_powersetCard]; exact Nat.choose_le_choose _ (size _ hx)
    _ = _ := by simp [smul_eq_mul]
  have miss : ¬B.powersetCard 2 ⊆ U := by
    intro sub
    have h := card_le_card sub
    rw [card_powersetCard] at h
    omega
  obtain ⟨P, pb, pu⟩ := not_subset.mp miss
  obtain ⟨sub, two⟩ := mem_powersetCard.mp pb
  obtain ⟨i, j, ne, rfl⟩ := card_eq_two.mp two
  refine ⟨i, sub (mem_insert_self _ _), j, sub (mem_insert_of_mem (mem_singleton_self _)), ne, ?_⟩
  intro x hx
  by_contra! bad
  apply pu
  exact mem_biUnion.mpr ⟨x, hx, mem_powersetCard.mpr ⟨insert_subset bad.1 (singleton_subset_iff.mpr bad.2), card_pair ne⟩⟩

end Green51CircuitContraction
#print axioms Green51CircuitContraction.avoid_marked_pair
