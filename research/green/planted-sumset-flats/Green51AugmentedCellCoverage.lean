import Green51AdversarialCellSums
import Green51MarkedCouponDeletions
import Green51IndependentMarkedCells

/-! # Uniform cell estimates for all insertions up to a cardinality budget -/

open scoped Pointwise

open Finset Green51UniformSliceFlatLaw Green51RectangularGraphFlats
namespace Green51PlantedSumsetFlats
open scoped Classical
variable {I L Y : Type*} [Fintype I] [Fintype L] [AddCommGroup L] [DecidableEq L] [Fintype Y] [DecidableEq Y]

noncomputable def augmented_cover (I : Type*) [Fintype I] (c : Y) (T : Finset L) (u : ℕ) : Finset (I→L→Y) :=
  univ.filter fun f => ∃ R : Finset (I×L), R.card ≤ u ∧
    T ⊆ extra_letters c f R ∪ univ.biUnion fun i => cell_sums c (f i)

theorem augmented_cases (c : Y) (T : Finset L) (r u : ℕ) :
    augmented_cover I c T u ⊆ many_sites I (marked_at_least c r) 1 ∪
       (many_sites I (marked_at_least c 3) r ∪ near_marks I (cell_sums c) T (u*(r+u)+r^3)) := by
  classical
  intro f hf
  obtain ⟨R,sz,cover⟩ := (mem_filter.mp hf).2
  by_cases big : ∃ i, f i∈marked_at_least c r
  · obtain ⟨i,hi⟩ := big
    apply mem_union_left
    simp only [many_sites,mem_filter,mem_univ,true_and]
    exact card_pos.mpr ⟨i,by simpa only [mem_filter,mem_univ,true_and] using hi⟩
  apply mem_union_right
  by_cases many : f∈many_sites I (marked_at_least c 3) r
  · exact mem_union_left _ many
  apply mem_union_right
  have maxi (i : I) : (marked c (f i)).card ≤ r := by
    by_contra! gt
    exact big ⟨i,mem_filter.mpr ⟨mem_univ _,gt.le⟩⟩
  have upper (i : I) : (cell_sums c (f i)).card ≤ r^2 :=
    (cell_sums_card ..).trans ((Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left (maxi i) _))
  have heavy : (multiple_sites (cell_sums c) f).card ≤ r := by
    by_contra! gt
    apply many
    simp only [many_sites,mem_filter,mem_univ,true_and]
    apply gt.le.trans (card_le_card ?_)
    intro i hi
    simp only [marked_at_least,mem_filter,mem_univ,true_and]
    exact multiple_implies_three (mem_filter.mp hi).2
  have penalty := (extra_card c f R r maxi).trans (Nat.mul_le_mul sz (Nat.add_le_add_left sz r))
  have b := almost_marked (cell_sums c) T (extra_letters c f R) f cover upper heavy
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  change T.card-(u*(r+u)+r^3) ≤ ((T.image some)∩observed_marks (cell_sums c) f).card
  rw [Nat.sub_le_iff_le_add]
  nlinarith only [b,penalty]

end Green51PlantedSumsetFlats

#print axioms Green51PlantedSumsetFlats.augmented_cover
#print axioms Green51PlantedSumsetFlats.augmented_cases
