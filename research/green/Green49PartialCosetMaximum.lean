import Green49CoordinateCosetRealization
import Green49BallWeightProfile

/-! # The exact maximum partial Hamming-ball cover -/

open Finset
open scoped Classical Pointwise

namespace Green49PartialCosetMaximum

open Green49CosetInformationSets Green49PartialCosetSlices Green49BallCoordinateSections
open Green49BallWeightProfile Green49CoordinateCosetRealization

/-- Number of points of the ball in the chosen union of cosets. -/
noncomputable def hits {n : ℕ} (W : Submodule F (𝔽₂ n)) (T : Finset (𝔽₂ n)) (r : ℕ) : ℕ :=
  ((ball n r).filter (fun x => x ∈ (T : Set (𝔽₂ n)) + W)).card

theorem profile_of_coordinates {n : ℕ} (J : Finset (Fin n)) (r m : ℕ) :
    (∑ u : J → F, min m
      (univ.filter (fun y : Outside J → F => weight u + weight y ≤ r)).card) =
      profile J.card (n-J.card) r m := by
  have out : Fintype.card (Outside J) = n - J.card := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using
      Fintype.card_subtype_compl (fun i : Fin n => i ∈ J)
  calc
    _ = ∑ u : J → F, min m (sectionSize (n-J.card) r (weight u)) := by
      apply sum_congr rfl
      intro u _
      congr 1
      convert! (section_card (I := Outside J) (weight u) r).trans (by rw [out]) using 4
    _ = _ := by
      have eq := sum_profile (I := J) (n-J.card) r m
      rw [Fintype.card_coe] at eq
      convert! eq using 3

/-- Arbitrary subspaces and arbitrary choices of coset representatives satisfy the profile. -/
theorem upper {n : ℕ} (W : Submodule F (𝔽₂ n)) (T : Finset (𝔽₂ n)) (r m : ℕ)
    (budget : T.card ≤ m) :
    hits W T r ≤ profile (Module.finrank F W) (n-Module.finrank F W) r m := by
  obtain ⟨J, dim, bij⟩ := exists_information_set W
  rw [← dim, ← profile_of_coordinates J]
  exact (ball_upper J W bij.1 T r).trans (sum_le_sum (fun u _ => min_le_min_right _ budget))

/-- For each rank and budget a single coordinate family attains the formula at every radius. -/
theorem attain {n d : ℕ} (hd : d ≤ n) (m : ℕ) :
    ∃ W : Submodule F (𝔽₂ n), ∃ T : Finset (𝔽₂ n), Module.finrank F W = d ∧ T.card ≤ m ∧
      ∀ r, hits W T r = profile d (n-d) r m := by
  obtain ⟨J, _, dim⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (by simpa using hd)
  obtain ⟨T, size, eq⟩ := simultaneous J m
  exact ⟨space J, T, (dimension J).trans dim, size, fun r => by
    simpa only [hits, profile_of_coordinates, dim] using eq r⟩

/-- The profile also bounds spaces of dimension *at most* the stated rank. -/
theorem rank_budget {n d : ℕ} (hd : d ≤ n) (W : Submodule F (𝔽₂ n)) (T : Finset (𝔽₂ n))
    (small : Module.finrank F W ≤ d) (r m : ℕ) (budget : T.card ≤ m) :
    hits W T r ≤ profile d (n-d) r m := by
  obtain ⟨J, dim, _⟩ := exists_information_set W
  obtain ⟨D, sub, _, dimD⟩ := exists_subsuperset_card_eq (subset_univ J)
    (dim.trans_le small) (by simpa using hd)
  obtain ⟨U, size, eq⟩ := simultaneous J m
  have contained : space J ≤ space D := by
    intro x hx
    apply (mem_space D x).mpr
    funext i
    exact congrFun ((mem_space J x).mp hx) (⟨i.val, fun h => i.property (sub h)⟩ : Outside J)
  have more : hits (space J) U r ≤ hits (space D) U r := by
    apply card_le_card
    intro x hx
    obtain ⟨hb, t, ht, w, hw, h⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hb,t,ht,w,contained hw,h⟩
  calc
    hits W T r ≤ profile (Module.finrank F W) (n-Module.finrank F W) r m := upper W T r m budget
    _ = hits (space J) U r := by simpa only [hits, profile_of_coordinates, dim] using (eq r).symm
    _ ≤ hits (space D) U r := more
    _ ≤ profile d (n-d) r m := by simpa only [dimension, dimD] using upper (space D) U r m size

end Green49PartialCosetMaximum

#print axioms Green49PartialCosetMaximum.upper
#print axioms Green49PartialCosetMaximum.attain
#print axioms Green49PartialCosetMaximum.rank_budget
