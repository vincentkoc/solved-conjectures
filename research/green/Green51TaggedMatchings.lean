import Green51TwoBitExpansion
import Green51SixPointMatchings
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Hamming weight of binary tagged matching families -/

open Finset Green53ParityThreshold Green51CircuitMatching
namespace Green51SixBlocks
variable {ι β : Type*} [DecidableEq ι] [DecidableEq β]

def signal (M : Finset ι) (Q : ι → Finset β) (w : ι → Tag) (z : β) : Tag :=
  ∑ i ∈ M, if z ∈ Q i then w i else 0

private theorem bit_indicator (M : Finset ι) (Q : ι → Finset β) (v : ι → Fin 2) (z : β) :
    (if z ∈ bits Q (M.filter (fun i => v i ≠ 0)) then (1 : F) else 0) =
      ∑ i ∈ M, if z ∈ Q i then (v i : Fin 2) else 0 := by
  rw [bits_indicator, sum_filter]
  apply sum_congr rfl
  intro i _
  have cases : v i=0 ∨ v i=1 := by omega
  rcases cases with h|h <;> by_cases hz : z ∈ Q i <;> simp [h, hz] <;> rfl

theorem signal_support (Z : Finset β) (M : Finset ι) (Q : ι → Finset β) (w : ι → Tag)
    (sub : ∀ i ∈ M, Q i ⊆ Z) (nz : ∀ i ∈ M, w i ≠ 0)
    (expand : ∀ T ⊆ M, T.card ≤ (bits Q T).card) :
    M.card ≤ (Z.filter (fun z => signal M Q w z ≠ 0)).card := by
  classical
  let U := M.filter fun i => (w i).1 ≠ 0
  let V := M.filter fun i => (w i).2 ≠ 0
  have cov : U ∪ V = M := by
    ext i
    simp only [U, V, mem_union, mem_filter]
    constructor
    · grind
    · intro hi
      by_cases h : (w i).1 = 0
      · right
        exact ⟨hi, fun h' => nz i hi (Prod.ext h h')⟩
      · exact Or.inl ⟨hi, h⟩
  apply (two_bit_support M Q expand cov).trans
  apply card_le_card
  intro z hz
  have inz (A : Finset ι) (ha : A ⊆ M) : bits Q A ⊆ Z :=
    (bits_subset Q A).trans (biUnion_subset.mpr (fun i hi => sub i (ha hi)))
  have left := bit_indicator M Q (fun i => (w i).1) z
  have right := bit_indicator M Q (fun i => (w i).2) z
  have first : (signal M Q w z).1 = ∑ i ∈ M, if z ∈ Q i then (w i).1 else 0 := by
    simp only [signal, Prod.fst_sum]
    apply sum_congr rfl
    intro i _
    split <;> rfl
  have second : (signal M Q w z).2 = ∑ i ∈ M, if z ∈ Q i then (w i).2 else 0 := by
    simp only [signal, Prod.snd_sum]
    apply sum_congr rfl
    intro i _
    split <;> rfl
  rw [← first] at left
  rw [← second] at right
  rcases mem_union.mp hz with h|h
  · refine mem_filter.mpr ⟨inz U (filter_subset _ _) h,?_⟩
    intro zero
    change z ∈ bits Q (M.filter _) at h
    simp [h, zero] at left
    exact (by decide : (1 : Fin 2) ≠ 0) left
  · refine mem_filter.mpr ⟨inz V (filter_subset _ _) h,?_⟩
    intro zero
    change z ∈ bits Q (M.filter _) at h
    simp [h, zero] at right
    exact (by decide : (1 : Fin 2) ≠ 0) right

end Green51SixBlocks
#print axioms Green51SixBlocks.signal
#print axioms Green51SixBlocks.signal_support
