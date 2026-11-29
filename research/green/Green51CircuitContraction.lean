import Green51OddCircuitSlices

/-! # Shortest odd circuits bound parity-preserving presentations -/

open Finset Green53ParityThreshold Green51NearThreshold
open scoped Classical Pointwise symmDiff
namespace Green51CircuitContraction
open Green51GirthFrame
variable {G : Type*} [AddCommGroup G] [Module F G] [DecidableEq G]

/-- Cancel pairs of equal letters while preserving both the binary sum and length parity. -/
theorem support_list (xs : List G) :
    ∃ P : Finset G, (∀ z ∈ P, z ∈ xs) ∧ P.card ≤ xs.length ∧ P.card % 2 = xs.length % 2 ∧ (∑ p ∈ P, p) = xs.sum := by
  classical
  induction xs with
  | nil => exact ⟨∅, by simp, by simp, by simp, by simp⟩
  | cons a l ih =>
    obtain ⟨P, inL, sz, pr, sum⟩:= ih
    by_cases ap : a ∈ P
    · refine ⟨P.erase a, fun z hz => List.mem_cons_of_mem _ (inL z (mem_erase.mp hz).2), ?_, ?_, ?_⟩
      · rw [card_erase_of_mem ap, List.length_cons]; omega
      · have pos := card_pos.mpr ⟨a, ap⟩
        rw [card_erase_of_mem ap, List.length_cons]; omega
      · have s := P.add_sum_erase id ap
        change a + (∑ p ∈ P.erase a, p) = (∑ p ∈ P, p) at s
        rw [List.sum_cons, ←sum, ←s, ←add_assoc, ZModModule.add_self, zero_add]
    · exact ⟨insert a P, fun z hz => (mem_insert.mp hz).elim (fun h => List.mem_cons.mpr (Or.inl h))
        (fun p => List.mem_cons_of_mem _ (inL z p)), by rw [card_insert_of_notMem ap, List.length_cons]; omega,
        by rw [card_insert_of_notMem ap, List.length_cons]; omega, by rw [sum_insert ap, sum, List.sum_cons]⟩

/-- A circuit subset minimizes length among equal-sum direction words of the same parity. -/
theorem contraction {D C S : Finset G} (m : ShortestOddCircuit D C) (sc : S ⊆ C) (xs : List G)
    (inside : ∀ z ∈ xs, z ∈ D) (par : S.card % 2 = xs.length % 2) (eq : (∑ s ∈ S, s) = xs.sum) : S.card ≤ xs.length := by
  obtain ⟨P, mem, sz, pr, sum⟩ := support_list xs
  have size := card_sdiff_add_card_eq_card sc
  have odd := m.2.1
  rw [Nat.odd_iff] at odd
  have e := (circuit_complement_sum sc m.2.2.1).trans (eq.trans sum.symm)
  have h := word_bound m (sdiff_subset.trans m.1) (fun z hz => inside z (mem z hz))
    (show Odd ((C \ S).card + P.card) by rw [Nat.odd_iff]; omega) e
  omega

end Green51CircuitContraction
#print axioms Green51CircuitContraction.support_list
#print axioms Green51CircuitContraction.contraction
