import Green51OddCircuitSlices

/-! # The three parity cuts of two binary signatures -/

open Finset Green53ParityThreshold Green51GirthFrame
open scoped Classical symmDiff
namespace Green51DirectionCapacity
variable {G : Type*} [AddCommGroup G] [Module F G] [DecidableEq G]

/-- In an even zero relation, at most half its elements can lie on a shortest odd circuit. -/
theorem capacity {D C R : Finset G} (hC : ShortestOddCircuit D C)
    (sub : R ⊆ D) (even : Even R.card) (zero : (∑ x ∈ R, x) = 0) :
    (C ∩ R).card ≤ (R \ C).card := by
  have size := (card_symmDiff_parts C R).2
  have sum := Green51FourSpace.subset_sum_add id C R
  change (∑ x ∈ C ∆ R, x) = (∑ x ∈ C, x) + ∑ x ∈ R, x at sum
  rw [zero,hC.2.2.1, zero_add] at sum
  have inside : C ∆ R ⊆ D := by
    intro x hx
    rcases mem_symmDiff.mp hx with h | h
    · exact hC.1 h.1
    · exact sub h.1
  have odd := hC.2.1
  have lower := hC.2.2.2 _ inside (by
    rw [Nat.odd_iff] at odd ⊢
    rw [Nat.even_iff] at even
    omega) sum
  have right := card_sdiff_add_card_inter R C
  rw [inter_comm R C] at right
  omega

/-- The sum of binary scalars counts the ones modulo two. -/
theorem weight {ι : Type*} (S : Finset ι) (f : ι → F) :
    (∑ x ∈ S, f x) = ((S.filter (fun x => f x = 1)).card : F) := by
  calc
    _ = ∑ x ∈ S, (if f x = 1 then (1:F) else 0) := by
      apply sum_congr rfl
      intro x _
      have bits : ∀ v : F, v = 0 ∨ v = 1 := by decide
      rcases bits (f x) with h | h <;> simp [h]
    _ = _ := by rw [←sum_filter]; simp

end Green51DirectionCapacity

#print axioms Green51DirectionCapacity.capacity
#print axioms Green51DirectionCapacity.weight
