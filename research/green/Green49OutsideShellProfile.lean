import Green49PartialCosetMaximum
import Green49BinomialModeBounds

/-! # The profile at complete outside shells -/

open Finset
open scoped Classical Pointwise

namespace Green49OutsideShellProfile

open Green49CosetInformationSets Green49PartialCosetSlices Green49BallCoordinateSections
open Green49BallWeightProfile Green49PartialCosetMaximum Green49BinomialModeBounds

theorem ball_count (n r : ℕ) : (ball n r).card = volume n r := by
  have eq := section_card (I := Fin n) 0 r
  simp only [zero_add, sectionSize, zero_le, if_true, Nat.sub_zero, Fintype.card_fin] at eq
  unfold ball volume
  convert! eq using 3
  ext; simp

def lowerSet {n : ℕ} (J : Finset (Fin n)) (r s : ℕ) :=
  (ball n r).filter (fun x => weight ((split J x).2) ≤ s)

def upperSet {n : ℕ} (J : Finset (Fin n)) (r s : ℕ) :=
  (ball n r).filter (fun x => ¬weight ((split J x).2) ≤ s)

theorem split_counts {n : ℕ} (J : Finset (Fin n)) (r s : ℕ) :
    (lowerSet J r s).card + (upperSet J r s).card = volume n r := by
  rw [← ball_count]
  exact card_filter_add_card_filter_not _

/-- Intersecting two radial cutoffs takes the smaller of their two sizes. -/
theorem nested {I : Type*} [Fintype I] (i r s : ℕ) :
    (univ.filter (fun y : I → F => weight y ≤ s ∧ i + weight y ≤ r)).card =
    min (volume (Fintype.card I) s)
      (univ.filter (fun y : I → F => i + weight y ≤ r)).card := by
  classical
  let L := univ.filter (fun y : I → F => weight y ≤ s)
  let U := univ.filter (fun y : I → F => i + weight y ≤ r)
  have num : L.card = volume (Fintype.card I) s := by
    simpa [L,volume,sectionSize] using section_card (I := I) 0 s
  rw [← num]
  by_cases small : i+s ≤ r
  · have sub : L ⊆ U := by
      intro y hy
      exact mem_filter.mpr ⟨mem_univ _, (Nat.add_le_add_left (mem_filter.mp hy).2 _).trans small⟩
    rw [min_eq_left (card_le_card sub)]
    congr 1
    ext y
    simp only [L,mem_filter,mem_univ,true_and,and_iff_left_iff_imp]
    omega
  · have sub : U ⊆ L := by
      intro y hy
      have h := (mem_filter.mp hy).2
      exact mem_filter.mpr ⟨mem_univ _, by omega⟩
    rw [min_eq_right (card_le_card sub)]
    congr 1
    ext y
    simp only [U,mem_filter,mem_univ,true_and,and_iff_right_iff_imp]
    omega

/-- A full outside shell of labels gives the exact optimal fraction at its budget. -/
theorem complete_shell {n : ℕ} (J : Finset (Fin n)) (r s : ℕ) :
    (lowerSet J r s).card = profile J.card (n-J.card) r (volume (n-J.card) s) := by
  have nc : Fintype.card (Outside J) = n-J.card := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using
      Fintype.card_subtype_compl (fun i : Fin n => i ∈ J)
  rw [← profile_of_coordinates J, card_eq_sum_card_fiberwise (f := read J) (t := univ)
    (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro u _
  rw [lowerSet, fibre_card J r u (fun y => weight y ≤ s)]
  have eq := nested (I := Outside J) (weight u) r s
  rw [nc] at eq
  convert! eq using 4
  ext; simp

theorem profile_monotone (d b r : ℕ) : Monotone (profile d b r) := by
  intro m l h
  unfold profile
  apply sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (min_le_min_right _ h)

end Green49OutsideShellProfile

#print axioms Green49OutsideShellProfile.ball_count
#print axioms Green49OutsideShellProfile.complete_shell
#print axioms Green49OutsideShellProfile.profile_monotone
