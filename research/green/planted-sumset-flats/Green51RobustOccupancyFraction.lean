import Green51AugmentedCellCoverage
import Green51MarkedCellOccupancy

/-! # Probability of a target flat being fillable after adversarial insertions -/

open scoped Pointwise

open Finset Green51UniformSliceFlatLaw Green51RectangularGraphFlats
namespace Green51PlantedSumsetFlats
open scoped Classical
variable {I L Y : Type*} [Fintype I] [Fintype L] [AddCommGroup L] [DecidableEq L] [Fintype Y] [DecidableEq Y]

theorem site_tail (c : Y) (v j : ℕ) :
    ((many_sites I (marked_at_least (L:=L) c v) j).card:ℝ)/(Fintype.card (L→Y):ℝ)^Fintype.card I ≤
      ((Fintype.card I:ℝ)*((Fintype.card L:ℝ)/Fintype.card Y)^v)^j := by
  have mp : 0<Fintype.card Y := Fintype.card_pos_iff.mpr ⟨c⟩
  have kp : 0<Fintype.card (L→Y) := Fintype.card_pos_iff.mpr ⟨fun _ => c⟩
  have h := cross_ratio (marked_tail (L:=L) c v) (pow_pos mp _) kp
  have hh : ((marked_at_least (L:=L) c v).card:ℝ)/Fintype.card (L→Y) ≤ ((Fintype.card L:ℝ)/Fintype.card Y)^v := by
    simpa [div_pow] using h
  exact (site_ratio (I:=I) (marked_at_least c v) j kp).trans (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left hh (by positivity)) _)

noncomputable def insertion_fraction (I : Type*) [Fintype I] (c : Y) (T : Finset L) (u : ℕ) : ℝ :=
  ((augmented_cover I c T u).card:ℝ)/(Fintype.card (L→Y):ℝ)^Fintype.card I

theorem occupancy_bound (c : Y) (T : Finset L) (r u j : ℕ) (four : Fintype.card I=j*4)
    (sizes : Fintype.card I*Fintype.card L ≤ 2*Fintype.card Y^2) :
    let q : ℝ := Fintype.card I
    let a : ℝ := (Fintype.card L:ℝ)/Fintype.card Y
    insertion_fraction I c T u ≤ q*a^r+(q*a^3)^r+2^(u*(r+u)+r^3)*(31/32:ℝ)^T.card := by
  classical
  let l := u*(r+u)+r^3
  let K := Fintype.card (L→Y)
  let W : ℝ := (K:ℝ)^Fintype.card I
  have mp : 0<Fintype.card Y := Fintype.card_pos_iff.mpr ⟨c⟩
  have kp : 0<K := Fintype.card_pos_iff.mpr ⟨fun _ => c⟩
  have each (z : L) (_ : z∈T) : Fintype.card I*(univ.filter fun f : L→Y => z∈cell_sums c f).card ≤ 2*K := by
    have h := Nat.mul_le_mul_left (Fintype.card I) (individual_sum_count c z)
    have v := Nat.mul_le_mul_right K sizes
    apply Nat.le_of_mul_le_mul_right (c:=Fintype.card Y^2) _ (pow_pos mp _)
    dsimp only [K] at *
    nlinarith only [h,v]
  have marks := near_mark_fraction (cell_sums c) T l j kp four each
  have raw := (card_le_card (augmented_cases (I:=I) c T r u)).trans
    ((card_union_le ..).trans (Nat.add_le_add_left (card_union_le ..) _))
  have scaled := div_le_div_of_nonneg_right (show ((augmented_cover I c T u).card:ℝ) ≤
    (many_sites I (marked_at_least (L:=L) c r) 1).card+((many_sites I (marked_at_least (L:=L) c 3) r).card:ℝ)
      +(near_marks I (cell_sums c) T l).card by exact_mod_cast raw.trans_eq (Nat.add_assoc ..).symm)
    (show 0 ≤ W by dsimp [W,K]; positivity)
  simp only [add_div] at scaled
  have first := site_tail (I:=I) (L:=L) c r 1
  rw [pow_one] at first
  have many := site_tail (I:=I) (L:=L) c 3 r
  unfold insertion_fraction
  dsimp only [W,K,l] at scaled marks
  linarith only [scaled,first,many,marks]

end Green51PlantedSumsetFlats

#print axioms Green51PlantedSumsetFlats.site_tail
#print axioms Green51PlantedSumsetFlats.insertion_fraction
#print axioms Green51PlantedSumsetFlats.occupancy_bound
