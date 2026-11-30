import Mathlib

/-! # Difference weights of a ternary Boolean cube -/

open Finset
open scoped Classical

namespace Green26TernaryDifferenceWeights

abbrev F := ZMod 3

/-- Number of digit pairs in the Boolean alphabet with given difference. -/
def digit (v : F) : ℕ := if v = 0 then 2 else 1

def choices (v : F) : Finset F :=
  univ.filter fun y => (y = 0 ∨ y = 1) ∧ (y+v = 0 ∨ y+v = 1)

theorem choices_card (v : F) : #(choices v) = digit v := by
  fin_cases v <;> decide

def weight {ι : Type*} [Fintype ι] (v : ι → F) : ℕ := ∏ i, digit (v i)

theorem difference_count {ι : Type*} [Fintype ι] (v : ι → F) :
    #((univ : Finset (ι → F)).filter fun y =>
      (∀ i, y i = 0 ∨ y i = 1) ∧ (∀ i, y i+v i = 0 ∨ y i+v i = 1)) = weight v := by
  classical
  have heq : (univ.filter fun y : ι → F =>
      (∀ i, y i = 0 ∨ y i = 1) ∧ (∀ i, y i+v i = 0 ∨ y i+v i = 1)) =
      Fintype.piFinset (fun i => choices (v i)) := by
    ext y
    simp [choices,forall_and]
  simp [heq,Fintype.card_piFinset,weight,choices_card]

theorem total {ι : Type*} [Fintype ι] : ∑ v : ι → F, weight v = 4 ^ Fintype.card ι := by
  classical
  rw [show (∑ v : ι → F, weight v) = ∏ _i : ι, ∑ t : F, digit t from
    (Fintype.prod_sum (fun _ (t : F) => digit t)).symm]
  simp [show (∑ t : F, digit t) = 4 by decide]

theorem square_total {ι : Type*} [Fintype ι] :
    ∑ v : ι → F, (weight v)^2 = 6 ^ Fintype.card ι := by
  classical
  calc
    _ = ∑ v : ι → F, ∏ i, (digit (v i))^2 := by simp [weight,Finset.prod_pow]
    _ = ∏ _i : ι, ∑ t : F, (digit t)^2 :=
      (Fintype.prod_sum (fun _ (t : F) => (digit t)^2)).symm
    _ = _ := by simp [show (∑ t : F, (digit t)^2) = 6 by decide]

theorem expansion {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → F) :
    weight v = ∑ T : Finset ι, if ∀ i ∈ T, v i = 0 then 1 else 0 := by
  classical
  let Z := univ.filter fun i => v i = 0
  have hw : weight v = 2^#Z := by
    simp [weight,digit,Z,Finset.prod_ite]
  rw [hw, ← Finset.card_powerset]
  have h : Z.powerset = univ.filter (fun T : Finset ι => ∀ i ∈ T, v i = 0) := by
    ext T
    simp [Z,Finset.subset_iff]
  rw [h]
  rw [Finset.card_filter]

end Green26TernaryDifferenceWeights

#print axioms Green26TernaryDifferenceWeights.choices_card
#print axioms Green26TernaryDifferenceWeights.difference_count
#print axioms Green26TernaryDifferenceWeights.total
#print axioms Green26TernaryDifferenceWeights.square_total
#print axioms Green26TernaryDifferenceWeights.expansion
