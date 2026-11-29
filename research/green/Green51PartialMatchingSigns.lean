import Green51MatchingIncidenceMoments
import Green51SixMatchingFrequencies

/-! # Parity after keeping a perfect matching or dropping one edge -/

open Finset Green51SixBlocks Green51MatchingFrequency
namespace Green51PartialMatchings

abbrev Choice := Factor × Fin 7

def slots (s : Fin 7) : Finset (Fin 3) := univ.filter fun j => j.val ≠ s.val

def selected (x : Choice) : Finset Edge := (slots x.2).image (edgeAt x.1)

theorem selected_matching (x : Choice) : IsMatching (selected x) :=
  matching_mono (factors x.1).2 (image_subset_image (filter_subset _ _))

theorem size_sum : (∑ x : Choice, (selected x).card) = 270 := by decide +kernel

def paritySign (H : Finset Edge) (x : Choice) : ℤ :=
  ∏ e ∈ selected x, if e ∈ H then -1 else 1

private def weight (m : Fin 3 → Bool) : ℤ := ∑ j, if m j then 1 else 0

private def signedSlots (m : Fin 3 → Bool) (s : Fin 7) : ℤ :=
  ∏ j ∈ slots s, if m j then -1 else 1

private def cost (t : ℤ) : ℤ := if t=0 then 0 else if t=1 then 3 else if t=2 then 1 else 2

private theorem slot_table : ∀ m : Fin 3 → Bool,
    (∑ s, signedSlots m s) = 7 - 4 * cost (weight m) ∧
    cost (weight m) ≤ 3 ∧ weight m ≤ 2 * cost (weight m) ∧
    11 * weight m - 5 * (weight m)^2 ≤ 2 * cost (weight m) := by decide +kernel

private theorem weight_eq (H : Finset Edge) (b : Factor) :
    weight (fun j => decide (edgeAt b j ∈ H)) = hits H b := by
  unfold hits factorEntry
  have reindex : (∑ e ∈ matching b, if e ∈ H then (1:ℤ) else 0) =
      ∑ j, if edgeAt b j ∈ H then (1:ℤ) else 0 := by
    rw [matching, sum_image (fun j _ k _ h => edgeAt_inj _ _ _ h)]
  unfold weight
  simp only [decide_eq_true_eq]
  rw [← reindex]
  simp [Finset.filter_mem_eq_inter, inter_comm]

private theorem local_row (H : Finset Edge) (b : Factor) :
    (∑ s, paritySign H (b,s)) = 7 - 4 * cost (hits H b) ∧
    cost (hits H b) ≤ 3 ∧ hits H b ≤ 2 * cost (hits H b) ∧
    11 * hits H b - 5 * (hits H b)^2 ≤ 2 * cost (hits H b) := by
  have h := slot_table (fun j => decide (edgeAt b j ∈ H))
  rw [weight_eq] at h
  convert h using 3
  unfold paritySign selected signedSlots
  simp [prod_image (fun j _ k _ eq => edgeAt_inj _ j k eq)]

private theorem cost_floor (H : Finset Edge) (ne : H.Nonempty) : 9 ≤ ∑ b, cost (hits H b) := by
  have first := sum_le_sum fun b (_ : b ∈ (univ : Finset Factor)) => (local_row H b).2.2.1
  have second := sum_le_sum fun b (_ : b ∈ (univ : Finset Factor)) => (local_row H b).2.2.2
  rw [← mul_sum, (totals H).1] at first
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, (totals H).1] at second
  have sq := squares H
  obtain ⟨u,v⟩ := degree_bounds H
  by_cases large : 6 ≤ H.card
  · omega
  · have lower := Finset.card_pos.mpr ne
    have choices : (H.card : ℤ) = 1 ∨ (H.card : ℤ) = 2 ∨ (H.card : ℤ) = 3 ∨
        (H.card : ℤ) = 4 ∨ (H.card : ℤ) = 5 := by omega
    rcases choices with c|c|c|c|c <;> rw [c] at second sq u v <;> linarith

/-- The seven choices have total sign determined by their original matching's marked edges. -/
theorem signed_row (H : Finset Edge) (b : Factor) :
    (∑ s, paritySign H (b,s)) =
      if hits H b=0 then 7 else if hits H b=1 then -5 else if hits H b=2 then 3 else -1 := by
  rw [(local_row H b).1]
  unfold cost
  split_ifs <;> norm_num

/-- Both ends of the range are attained among the 32,767 nonempty edge masks. -/
theorem sign_range (H : Finset Edge) (ne : H.Nonempty) :
    -75 ≤ ∑ x : Choice, paritySign H x ∧ (∑ x : Choice, paritySign H x) ≤ 69 := by
  rw [Fintype.sum_prod_type]
  simp_rw [(local_row H _).1]
  rw [sum_sub_distrib, ← mul_sum]
  have upper := sum_le_sum fun b (_ : b ∈ (univ : Finset Factor)) => (local_row H b).2.1
  have lower := cost_floor H ne
  norm_num [Factor] at upper ⊢
  constructor <;> linarith

end Green51PartialMatchings
#print axioms Green51PartialMatchings.Choice
#print axioms Green51PartialMatchings.slots
#print axioms Green51PartialMatchings.selected
#print axioms Green51PartialMatchings.selected_matching
#print axioms Green51PartialMatchings.size_sum
#print axioms Green51PartialMatchings.paritySign
#print axioms Green51PartialMatchings.sign_range
#print axioms Green51PartialMatchings.signed_row
