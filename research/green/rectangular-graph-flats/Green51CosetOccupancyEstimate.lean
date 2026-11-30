import Green51IndependentRowBlocks

/-! # A uniform three-term bound for coverage by coset blocks -/

open scoped Pointwise

open Finset
namespace Green51RectangularGraphFlats
open scoped Classical
variable {I H Y : Type*} [Fintype I] [Fintype H] [AddCommGroup H] [Module (ZMod 2) H] [DecidableEq H]
    [Fintype Y] [AddCommGroup Y] [DecidableEq Y]

noncomputable def coverage_fraction (I : Type*) [Fintype I] (T : Finset (H×Y)) : ℝ :=
  ((block_cover I T).card:ℝ)/((Fintype.card Y:ℝ)^Fintype.card H)^Fintype.card I

theorem occupancy_estimate (T : Finset (H×Y)) (r t j : ℕ) (nz : ∀ w∈T, w.1≠0)
    (room : r*(4*r^2)+t≤T.card) (four : Fintype.card I=j*4)
    (sizes : Fintype.card I*Fintype.card H≤2*Fintype.card Y) :
    let m : ℝ := Fintype.card I
    let a : ℝ := (Fintype.card H:ℝ)*T.card/Fintype.card Y
    coverage_fraction I T ≤ m*a^r+(m*a^2)^r+(T.card.choose t:ℝ)*(15/16:ℝ)^t := by
  classical
  let C := trials T
  let B := busy_block C r
  let D := univ.filter fun f : H→Y => 1<(found_labels T f).card
  let K : ℝ := Fintype.card (H→Y)
  let W := K^Fintype.card I
  let m : ℝ := Fintype.card I
  let a : ℝ := (Fintype.card H:ℝ)*T.card/Fintype.card Y
  have wp : 0<W := by dsimp [W,K];positivity
  have qp : 0<Fintype.card Y := Fintype.card_pos
  have kp : 0<Fintype.card (H→Y) := Fintype.card_pos
  have boundB := busy_count C r (fun _ h => trials_flip T h) (fun _ h => trials_loopless nz h)
  have b' := cross_ratio (boundB.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (trials_card T) r))) (pow_pos qp _) (pow_pos qp _)
  have b : (B.card:ℝ)/K≤a^r := by simpa [K,B,C,a,Fintype.card_fun,div_pow] using b'
  have d' := cross_ratio (multi_label_mass T nz) (pow_pos qp _) (pow_pos qp _)
  have d : (D.card:ℝ)/K≤a^2 := by simpa [K,D,a,Fintype.card_fun,div_pow] using d'
  have big : ((many_sites I B 1).card:ℝ)/W≤ m*a^r := by
    have h := site_ratio (I:=I) B 1 kp
    simp only [pow_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left b (by positivity))
  have mult : ((many_sites I D r).card:ℝ)/W≤(m*a^2)^r :=
    (site_ratio (I:=I) D r kp).trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left d (by positivity)) _)
  have each (z : H×Y) (hz : z∈T) : Fintype.card I*(univ.filter fun f : H→Y => z∈found_labels T f).card≤2*Fintype.card (H→Y) := by
    have h := one_label_mass T (nz z hz)
    have s := Nat.mul_le_mul_left (Fintype.card I) h
    have v := Nat.mul_le_mul_right (Fintype.card Y^Fintype.card H) sizes
    rw [Fintype.card_fun]
    apply Nat.le_of_mul_le_mul_right _ qp
    nlinarith only [s,v]
  have c' := cross_ratio (marks_count (found_labels T) T t j kp four each) (by positivity) (pow_pos kp _)
  have c : ((many_marks I (found_labels T) T t).card:ℝ)/W ≤ (T.card.choose t:ℝ)*(15/16:ℝ)^t := by
    simpa [W,K,div_pow,mul_div_assoc] using c'
  have raw := (card_le_card (block_cases (I:=I) T r t room)).trans
    ((card_union_le ..).trans (Nat.add_le_add_left (card_union_le ..) _))
  change (block_cover I T).card≤(many_sites I B 1).card+((many_sites I D r).card+(many_marks I (found_labels T) T t).card) at raw
  have scaled := div_le_div_of_nonneg_right (show ((block_cover I T).card:ℝ)≤
    (many_sites I B 1).card+((many_sites I D r).card:ℝ)+(many_marks I (found_labels T) T t).card by
      exact_mod_cast raw.trans_eq (Nat.add_assoc ..).symm) wp.le
  simp only [add_div] at scaled
  have same : coverage_fraction I T=((block_cover I T).card:ℝ)/W := by simp [coverage_fraction,W,K,Fintype.card_fun]
  rw [same]
  linarith

end Green51RectangularGraphFlats

#print axioms Green51RectangularGraphFlats.coverage_fraction
#print axioms Green51RectangularGraphFlats.occupancy_estimate
