import Green51PartialMatchingBias
import Green51SharedCoordinateBudget
import Mathlib.Algebra.Order.BigOperators.Expect

/-! # Averaging the expansion over independent partial matchings -/

open Finset Green51SixBlocks Green51CircuitMatching
open scoped BigOperators symmDiff
namespace Green51PartialMatchings
variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]

def marked (Q : ι → Edge → Finset β) (b : ι) (z : β) : Finset Edge :=
  univ.filter fun e => z ∈ Q b e

def output (Q : ι → Edge → Finset β) (x : ι → Choice) : Finset β :=
  bits (fun p : Row ι => Q p.1 p.2) (pack fun b => selected (x b))

private theorem sign_of_bits {α : Type*} [DecidableEq α] (T : Finset α) (Q : α → Finset β) (z : β) :
    (∏ i ∈ T, if z ∈ Q i then (-1:ℚ) else 1) = if z ∈ bits Q T then -1 else 1 := by
  induction T using Finset.induction with
  | empty => simp [bits]
  | insert i T hi ih =>
    rw [prod_insert hi, ih, show bits Q (insert i T) = Q i ∆ bits Q T from fold_insert hi]
    by_cases a : z ∈ Q i <;> by_cases b : z ∈ bits Q T <;> simp [mem_symmDiff, a,b]

theorem output_sign (Q : ι → Edge → Finset β) (x : ι → Choice) (z : β) :
    (if z ∈ output Q x then (-1:ℚ) else 1) = ∏ i, (paritySign (marked Q i z) (x i) : ℚ) := by
  unfold output
  rw [← sign_of_bits, pack, prod_sigma]
  simp [paritySign, marked, Int.cast_prod, apply_ite]

def occupancy (Q : ι → Edge → Finset β) (z : β) : ℚ :=
  𝔼 x : ι → Choice, if z ∈ output Q x then 1 else 0

theorem occupancy_identity (Q : ι → Edge → Finset β) (z : β) :
    1 - 2 * occupancy Q z = ∏ i, bias (marked Q i z) := by
  have eq (x : ι → Choice) :
      1 - 2 * (if z ∈ output Q x then (1:ℚ) else 0) = ∏ i, (paritySign (marked Q i z) (x i) : ℚ) := by
    rw [← output_sign]
    split <;> norm_num
  unfold bias
  rw [← product_average (fun i s => (paritySign (marked Q i z) s : ℚ))]
  simp_rw [← eq]
  rw [expect_sub_distrib, ← mul_expect, Fintype.expect_const]
  rfl

theorem occupancy_cap (Z : Finset β) (Q : ι → Edge → Finset β) (z : β) :
    occupancy Q z ≤ 6/7 - 6/49 * (if z ∈ shared Z Q then 1 else 0) := by
  have h := occupancy_identity Q z
  by_cases hz : z ∈ shared Z Q
  · obtain ⟨b,c,bc,⟨e,he⟩,⟨f,hf⟩⟩ := (mem_filter.mp hz).2
    have l := shared_product_lower (fun i => marked Q i z) bc
      ⟨e, mem_filter.mpr ⟨mem_univ _, he⟩⟩ ⟨f, mem_filter.mpr ⟨mem_univ _, hf⟩⟩
    rw [if_pos hz]
    linarith
  · rw [if_neg hz]
    linarith [product_lower (fun i => marked Q i z)]

theorem expected_input (Z : Finset β) (Q : ι → Edge → Finset β) (sub : ∀ b e, Q b e ⊆ Z)
    (grow : Expands Q) : 18/7 * (Fintype.card ι : ℚ) ≤ ∑ z ∈ Z, occupancy Q z := by
  have point (x : ι → Choice) : (∑ b, ((selected (x b)).card : ℚ)) ≤
      ∑ z ∈ Z, if z ∈ output Q x then (1:ℚ) else 0 := by
    have h := grow _ (pack_matching (fun b => selected (x b)) (fun b => selected_matching _))
    have inc : output Q x ⊆ Z := (bits_subset _ _).trans
      (biUnion_subset.mpr (fun p _ => sub p.1 p.2))
    rw [card_pack] at h
    simp only [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr inc, ←Nat.cast_sum]
    exact_mod_cast h
  have avg := expect_le_expect fun x (_ : x ∈ (univ : Finset (ι → Choice))) => point x
  rw [expect_sum_comm, expect_sum_comm] at avg
  have atSite (b : ι) : (𝔼 x : ι → Choice, ((selected (x b)).card : ℚ)) = 18/7 := by
    rw [coordinate_average b (fun s => ((selected s).card : ℚ)), Fintype.expect_eq_sum_div_card,
      ←Nat.cast_sum, size_sum]
    norm_num [Choice, Green51MatchingFrequency.Factor, Fintype.card_prod]
  simp only [atSite, sum_const, card_univ, nsmul_eq_mul] at avg
  simpa only [occupancy, mul_comm] using avg

theorem shared_budget (Z : Finset β) (Q : ι → Edge → Finset β) (sub : ∀ b e, Q b e ⊆ Z)
    (grow : Expands Q) : (shared Z Q).card ≤ 7 * (Z.card - 3 * Fintype.card ι) := by
  classical
  have input := expected_input Z Q sub grow
  have out := sum_le_sum (fun z (_ : z ∈ Z) => occupancy_cap Z Q z)
  have inc : shared Z Q ⊆ Z := filter_subset _ _
  rw [sum_sub_distrib, ← mul_sum, sum_boole, filter_mem_eq_inter, inter_eq_right.mpr inc] at out
  simp only [sum_const, nsmul_eq_mul] at out
  have bound : (shared Z Q).card + 21 * Fintype.card ι ≤ 7 * Z.card := by
    exact_mod_cast (show ((shared Z Q).card : ℚ) + 21 * Fintype.card ι ≤ 7 * Z.card by linarith)
  omega

end Green51PartialMatchings
#print axioms Green51PartialMatchings.marked
#print axioms Green51PartialMatchings.output
#print axioms Green51PartialMatchings.output_sign
#print axioms Green51PartialMatchings.occupancy
#print axioms Green51PartialMatchings.occupancy_identity
#print axioms Green51PartialMatchings.occupancy_cap
#print axioms Green51PartialMatchings.expected_input
#print axioms Green51PartialMatchings.shared_budget
