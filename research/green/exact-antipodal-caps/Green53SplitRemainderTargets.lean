import Green53FreePairPinRecovery
import Green53LocalPairDistance

/-! # Balancing the two endpoint distances outside the complete pairs -/

open scoped Pointwise

open Finset Green53BasisHoles Green53PairedComplements
namespace Green53ExactMedianCaps
open scoped Classical

theorem fixed_targets {n : ℕ} (y c : Cube n) :
    ∃ v : Cube n, ∃ A B : Finset (Fin n),
    A ⊆ remainder_sites y ∧ B ⊆ remainder_sites y ∧
    (n+(zeros y).card)/2≤(flipped_pairs y).card+A.card ∧
    (n+(zeros y).card)/2≤(flipped_pairs y).card+B.card ∧
    (∀ j∈A,v j≠c j) ∧ (∀ j∈B,v j+y j≠c j) := by
  classical
  let E := remainder_sites y \ zeros y
  obtain ⟨S,hS,hN⟩ := exists_subset_card_eq (Nat.div_le_self E.card 2)
  let A := zeros y ∪ S
  let B := zeros y ∪ (E \ S)
  let v (j : Fin n) := if j∈A then c j+1 else c j
  have ez : E ⊆ remainder_sites y := sdiff_subset
  have notz (j) (h : j∈E) : j∉zeros y := (mem_sdiff.mp h).2
  have disA : Disjoint (zeros y) S := disjoint_left.mpr fun j hz hs => notz j (hS hs) hz
  have disB : Disjoint (zeros y) (E \ S) := disjoint_left.mpr fun j hz hs =>
    notz j (mem_sdiff.mp hs).1 hz
  have cA : A.card=(zeros y).card+E.card/2 := by dsimp only [A]; rw [card_union_of_disjoint disA,hN]
  have cB : B.card=(zeros y).card+(E \ S).card := card_union_of_disjoint disB
  have tot := card_sdiff_add_card_eq_card hS
  have eqn := sharp_pair_arithmetic y
  change _=_+_+E.card/2 at eqn
  refine ⟨v,A,B,union_subset (zero_remainder y) (hS.trans ez),
    union_subset (zero_remainder y) (sdiff_subset.trans ez),by omega,by omega,?_,?_⟩
  · intro j hj
    simpa [v,hj] using (show c j+1≠c j from by simp)
  · intro j hj
    rcases mem_union.mp hj with hz|hs
    · have h := (mem_filter.mp hz).2
      have ha : j∈A := mem_union_left _ hz
      simp [v,h,ha]
    · have h : y j≠0 := fun he => notz j (mem_sdiff.mp hs).1 (mem_filter.mpr ⟨mem_univ _,he⟩)
      have ha : j∉A := fun he => (mem_union.mp he).elim (notz j (mem_sdiff.mp hs).1) (mem_sdiff.mp hs).2
      simpa [v,ha] using h

end Green53ExactMedianCaps

#print axioms Green53ExactMedianCaps.fixed_targets
