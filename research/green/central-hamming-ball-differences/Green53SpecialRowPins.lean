import Green53ShiftedCentrePairs

/-! # The extra pins needed to avoid a shifted pair of central balls -/

open scoped Pointwise

open Finset Green53BasisHoles
namespace Green53PairedComplements

local notation "F" => ZMod 2

def baseline (n : ℕ) : Finset (Fin n) := univ.image second_slot
def mixed_first {n : ℕ} (y : Cube n) := (mixed_pairs y).image first_slot
def paired_pins {n : ℕ} (y : Cube n) := baseline n ∪ mixed_first y

def target_word {n : ℕ} (c y : Cube n) (j : Fin n) : F :=
  if j.val%2=1 then c j+c ⟨j.val-1,by omega⟩+1 else c j+1+y j

theorem baseline_card (n : ℕ) : (baseline n).card=n/2 := by simp [baseline,card_image_of_injective _ second_injective]

theorem extra_pair_pins {n : ℕ} (y : Cube n) :
    (paired_pins y \ baseline n).card ≤ (univ.filter fun j => y j=0).card := by
  have incl : paired_pins y \ baseline n ⊆ mixed_first y := fun _ h =>
    (mem_union.mp (mem_sdiff.mp h).1).resolve_left (mem_sdiff.mp h).2
  exact (card_le_card incl).trans (card_image_le.trans (mixed_count y))

theorem target_distances {n : ℕ} (x y c : Cube n)
    (pins : ∀ j∈paired_pins y, pair_shear n x j=target_word c y j) :
    n/2 ≤ hammingDist x c ∧ n/2 ≤ hammingDist (x+y) c := by
  apply paired_shift_distance
  · intro k
    have h := pins (second_slot k) (mem_union_left _ (mem_image.mpr ⟨k,mem_univ _,rfl⟩))
    have odd : (second_slot k).val%2=1 := by dsimp [second_slot]; omega
    simpa [target_word,odd,second_slot,first_slot] using h
  · intro k hk
    have h := pins (first_slot k) (mem_union_right _ (mem_image.mpr ⟨k,hk,rfl⟩))
    have even : (first_slot k).val%2≠1 := by dsimp [first_slot]; omega
    simpa [target_word,even] using h

end Green53PairedComplements

#print axioms Green53PairedComplements.baseline
#print axioms Green53PairedComplements.mixed_first
#print axioms Green53PairedComplements.paired_pins
#print axioms Green53PairedComplements.target_word
#print axioms Green53PairedComplements.baseline_card
#print axioms Green53PairedComplements.extra_pair_pins
#print axioms Green53PairedComplements.target_distances
