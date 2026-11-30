import Mathlib

namespace Green27RichDirectionPacking

open Finset

variable {ι α : Type*} [DecidableEq α]

/-- The pairwise-intersection correction for a family of rich lines. -/
theorem packing (s : Finset ι) (L : ι → Finset α) (h : ℕ)
    (rich : ∀ i ∈ s, h ≤ (L i).card)
    (meet : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (L i ∩ L j).card ≤ 1) :
    h * s.card ≤ (s.biUnion L).card + s.card.choose 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hr : h ≤ (L i).card := rich i (by simp)
    have lower := ih (fun j hj => rich j (mem_insert_of_mem hj))
      (fun j hj l hl => meet j (mem_insert_of_mem hj) l (mem_insert_of_mem hl))
    have overlap : (L i ∩ s.biUnion L).card ≤ s.card := by
      rw [inter_biUnion]
      calc
        _ ≤ ∑ j ∈ s, (L i ∩ L j).card := card_biUnion_le
        _ ≤ ∑ _j ∈ s, 1 := sum_le_sum fun j hj =>
          meet i (by simp) j (mem_insert_of_mem hj) (fun e => hi (e ▸ hj))
        _ = _ := by simp
    have hu := card_union_add_card_inter (L i) (s.biUnion L)
    rw [card_insert_of_notMem hi, biUnion_insert, Nat.mul_add, Nat.mul_one,
      Nat.choose_succ_succ]
    simp only [Nat.choose_one_right]
    change h * s.card + h ≤ (L i ∪ s.biUnion L).card + (s.card + s.card.choose 2)
    omega

/-- Choosing exactly the richness many directions gives the triangular bound. -/
theorem quadratic (s : Finset ι) (L : ι → Finset α) (A : Finset α) (h : ℕ)
    (many : h ≤ s.card) (inside : ∀ i ∈ s, L i ⊆ A)
    (rich : ∀ i ∈ s, h ≤ (L i).card)
    (meet : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (L i ∩ L j).card ≤ 1) :
    h * (h + 1) ≤ 2 * A.card := by
  classical
  obtain ⟨t, hts, ht⟩ := exists_subset_card_eq many
  have q := packing t L h (fun i hi => rich i (hts hi))
    (fun i hi j hj => meet i (hts hi) j (hts hj))
  have sub : t.biUnion L ⊆ A := by
    intro x hx
    obtain ⟨i, hi, hx⟩ := mem_biUnion.mp hx
    exact inside i (hts hi) hx
  have hc := card_le_card sub
  rw [ht, Nat.choose_two_right] at q
  cases h with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_sub_one] at q
    have hd := Nat.div_mul_le_self ((n + 1) * n) 2
    nlinarith

end Green27RichDirectionPacking

#print axioms Green27RichDirectionPacking.packing
#print axioms Green27RichDirectionPacking.quadratic
