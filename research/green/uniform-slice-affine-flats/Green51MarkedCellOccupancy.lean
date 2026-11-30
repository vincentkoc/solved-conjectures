import Green51IndependentMarkedCells

/-! # A coupon bound for covering prescribed sums in independent marked cells -/

open scoped Pointwise

open Finset Green51RectangularGraphFlats
namespace Green51UniformSliceFlatLaw
open scoped Classical
variable {I L Y : Type*} [Fintype I] [Fintype L] [AddCommGroup L] [DecidableEq L] [Fintype Y] [DecidableEq Y]

noncomputable def cell_fraction (I : Type*) [Fintype I] (c : Y) (T : Finset L) : ℝ :=
  ((cell_cover I c T).card:ℝ)/(Fintype.card (L→Y):ℝ)^Fintype.card I

theorem cell_occupancy (c : Y) (T : Finset L) (r t j : ℕ)
    (room : r*r^2+t ≤ T.card) (four : Fintype.card I=j*4)
    (sizes : Fintype.card I*Fintype.card L ≤ 2*Fintype.card Y^2) :
    let q : ℝ := Fintype.card I
    let a : ℝ := (Fintype.card L:ℝ)/Fintype.card Y
    cell_fraction I c T ≤ q*a^r + (q*a^3)^r + (T.card.choose t:ℝ)*(15/16:ℝ)^t := by
  classical
  let M := Fintype.card Y
  let K := Fintype.card (L→Y)
  let W : ℝ := (K:ℝ)^Fintype.card I
  let a : ℝ := (Fintype.card L:ℝ)/M
  let q : ℝ := Fintype.card I
  have mp : 0<M := Fintype.card_pos_iff.mpr ⟨c⟩
  have kp : 0<K := Fintype.card_pos_iff.mpr ⟨fun _ => c⟩
  have wp : 0<W := pow_pos (by exact_mod_cast kp) _
  have one (v : ℕ) : ((marked_at_least (L:=L) c v).card:ℝ)/K ≤ a^v := by
    have h := cross_ratio (marked_tail (L:=L) c v) (pow_pos mp _) kp
    simpa [a,K,M,div_pow] using h
  have prob (h v : ℕ) : ((many_sites I (marked_at_least (L:=L) c v) h).card:ℝ)/W ≤ (q*a^v)^h :=
    (site_ratio (I:=I) (marked_at_least c v) h kp).trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (one v) (by positivity)) _)
  have each (z : L) (_ : z∈T) : Fintype.card I*(univ.filter fun f : L→Y => z∈cell_sums c f).card ≤ 2*K := by
    have h := Nat.mul_le_mul_left (Fintype.card I) (individual_sum_count c z)
    have v := Nat.mul_le_mul_right K sizes
    apply Nat.le_of_mul_le_mul_right (c:=M^2) _ (pow_pos mp _)
    dsimp only [K,M] at *
    nlinarith only [h,v]
  have marks := cross_ratio (marks_count (cell_sums c) T t j kp four each) (by positivity) (pow_pos kp _)
  have last : ((many_marks I (cell_sums c) T t).card:ℝ)/W ≤ (T.card.choose t:ℝ)*(15/16:ℝ)^t := by
    simpa [W,K,div_pow,mul_div_assoc] using marks
  have raw := (card_le_card (crowded_or_single (I:=I) c T r t room)).trans
    ((card_union_le ..).trans (Nat.add_le_add_left (card_union_le ..) _))
  have scaled := div_le_div_of_nonneg_right (show ((cell_cover I c T).card:ℝ) ≤
    (many_sites I (marked_at_least (L:=L) c r) 1).card+((many_sites I (marked_at_least (L:=L) c 3) r).card:ℝ)
      +(many_marks I (cell_sums c) T t).card by exact_mod_cast raw.trans_eq (Nat.add_assoc ..).symm) wp.le
  simp only [add_div] at scaled
  have first := prob 1 r
  simp only [pow_one] at first
  change ((cell_cover I c T).card:ℝ)/W ≤ q*a^r+(q*a^3)^r+(T.card.choose t:ℝ)*(15/16:ℝ)^t
  linarith only [scaled,first,prob r 3,last]

end Green51UniformSliceFlatLaw

#print axioms Green51UniformSliceFlatLaw.cell_fraction
#print axioms Green51UniformSliceFlatLaw.cell_occupancy
