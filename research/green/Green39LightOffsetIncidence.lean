import Mathlib

/-! # Sparse output windows with no accessible heavy translate bin -/

open Finset
open scoped Classical

namespace Green39LightOffsetIncidence

/-- Bins at or above the occupancy threshold. The normalization avoids rounding. -/
def heavy {I G : Type*} [DecidableEq G] (D : Finset I) (bin : I → Finset G)
    (T : Finset G) (r w : ℕ) : Finset I :=
  D.filter fun i => w ≤ 2*r*(T ∩ bin i).card

theorem heavy_cost {I G : Type*} [DecidableEq I] [DecidableEq G]
    (D : Finset I) (bin : I → Finset G) (T : Finset G)
    (dis : (D : Set I).PairwiseDisjoint bin) (r w : ℕ) :
    (heavy D bin T r w).card*w ≤ 2*r*T.card := by
  classical
  let H := heavy D bin T r w
  have bound : ∀ i ∈ H, w ≤ 2*r*(T ∩ bin i).card := fun i hi => (mem_filter.mp hi).2
  have sub : H ⊆ D := fun _ h => (mem_filter.mp h).1
  have dp : (H : Set I).PairwiseDisjoint (fun i => T ∩ bin i) := by
    intro i hi j hj ne
    exact (dis (sub hi) (sub hj) ne).mono inter_subset_right inter_subset_right
  have inside : H.biUnion (fun i => T ∩ bin i) ⊆ T := by
    intro x hx
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hx
    exact (mem_inter.mp h).1
  calc
    _ = ∑ _i∈H, w := by simp [H]
    _ ≤ ∑ i∈H, 2*r*(T ∩ bin i).card := sum_le_sum bound
    _ = 2*r*(H.biUnion (fun i => T ∩ bin i)).card := by rw [card_biUnion dp,mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card inside)

/-- One centre reaches at most two bins. If both are light, it cannot supply
one (r)th of the output block. -/
theorem light_row {I G : Type*} [DecidableEq G] (D : Finset I) (bin : I → Finset G)
    (T U : Finset G) (i j : I) (hi : i ∈ D) (hj : j ∈ D) (r w : ℕ)
    (li : i ∉ heavy D bin T r w) (lj : j ∉ heavy D bin T r w)
    (sub : T ∩ U ⊆ (T ∩ bin i) ∪ (T ∩ bin j)) : r*(T ∩ U).card < w := by
  have lt (a) (ha : a ∈ D) (no : a ∉ heavy D bin T r w) :
      2*r*(T ∩ bin a).card < w :=
    lt_of_not_ge fun le => no (mem_filter.mpr ⟨ha,le⟩)
  have h := Nat.mul_le_mul_left r ((card_le_card sub).trans (card_union_le ..))
  rw [Nat.mul_add] at h
  have l := lt i hi li
  have j' := lt j hj lj
  rw [Nat.mul_assoc] at l j'
  omega

theorem uncovered {A X : Type*} [DecidableEq X] (centres : Finset A) (block : Finset X)
    (outputs : A → Finset X) {r : ℕ} (rp : 0 < r) (wp : 0 < block.card)
    (few : centres.card ≤ r) (sparse : ∀ a∈centres, r*(outputs a).card < block.card) :
    ¬block ⊆ centres.biUnion outputs := by
  intro cover
  have localCap (a) (ha : a ∈ centres) : (outputs a).card ≤ (block.card-1)/r := by
    apply (Nat.le_div_iff_mul_le rp).mpr
    rw [Nat.mul_comm]
    have := sparse a ha
    omega
  have h := (card_le_card cover).trans (card_biUnion_le.trans (sum_le_sum localCap))
  simp only [sum_const,nsmul_eq_mul] at h
  have bound := Nat.mul_le_mul_right ((block.card-1)/r) few
  have cap := Nat.div_mul_le_self (block.card-1) r
  rw [Nat.mul_comm] at cap
  have total : block.card ≤ block.card-1 := (show block.card ≤ centres.card*((block.card-1)/r) by simpa using h).trans (bound.trans cap)
  omega

#print axioms heavy_cost
#print axioms light_row
#print axioms uncovered

end Green39LightOffsetIncidence
