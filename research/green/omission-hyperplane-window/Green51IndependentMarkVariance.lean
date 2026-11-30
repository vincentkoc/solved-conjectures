import Green51BernoulliMarkProducts

/-! # Mean and variance of the independent vacancy count -/

open scoped Pointwise

namespace Green51OmissionHyperplaneWindow
open Finset Green51GrowingOmissionLaw Green39WeightedSubsetAverage
open scoped Classical
variable {X : Type*} [DecidableEq X]

theorem expect_count (p : ℝ) (T : Finset X) :
    expect p T (fun D => (D.card:ℝ))=(T.card:ℝ)*p := by
  induction T using Finset.induction_on with
  | empty => simp [Green51GrowingOmissionLaw.expect]
  | @insert x T out ih =>
    have h : expect p T (fun D => ((insert x D).card:ℝ)) =
        expect p T (fun D => (D.card:ℝ)+1) := by
      apply expect_congr_on
      intro D sub
      simp [card_insert_of_notMem (fun hx => out (sub hx))]
    rw [expect_insert p out,h,expect_add,expect_const,ih,card_insert_of_notMem out]
    push_cast
    ring

theorem expect_count_square (p : ℝ) (T : Finset X) :
    expect p T (fun D => (D.card:ℝ)^2) =
      (T.card:ℝ)*p*(1-p)+((T.card:ℝ)*p)^2 := by
  induction T using Finset.induction_on with
  | empty => simp [Green51GrowingOmissionLaw.expect]
  | @insert x T out ih =>
    have h : expect p T (fun D => ((insert x D).card:ℝ)^2) =
        expect p T (fun D => (D.card:ℝ)^2+(2*(D.card:ℝ)+1)) := by
      apply expect_congr_on
      intro D sub
      rw [card_insert_of_notMem (fun hx => out (sub hx))]
      push_cast
      ring
    rw [expect_insert p out,h,expect_add,expect_add,expect_scale,expect_const,expect_count,ih,
      card_insert_of_notMem out]
    push_cast
    ring

theorem count_variance (p : ℝ) (T : Finset X) :
    expect p T (fun D => ((D.card:ℝ)-(T.card:ℝ)*p)^2)=(T.card:ℝ)*p*(1-p) := by
  let m := (T.card:ℝ)*p
  have eq (D : Finset X) : ((D.card:ℝ)-m)^2=(D.card:ℝ)^2+((-2*m)*(D.card:ℝ)+m^2) := by ring
  change expect p T (fun D => ((D.card:ℝ)-m)^2)=_
  simp_rw [eq]
  rw [expect_add,expect_add,expect_scale,expect_const,expect_count,expect_count_square]
  dsimp [m]
  ring

theorem count_tail {p : ℝ} (lo : 0≤p) (hi : p≤1) (T : Finset X) {t : ℝ} (ht : 0<t) :
    expect p T (fun D => if t≤|(D.card:ℝ)-(T.card:ℝ)*p| then (1:ℝ) else 0) ≤
      ((T.card:ℝ)*p*(1-p))/t^2 := by
  apply (le_div_iff₀ (sq_pos_of_pos ht)).mpr
  rw [mul_comm,←expect_scale,←count_variance]
  apply avg_mono lo (sub_nonneg.mpr hi)
  intro D _
  split_ifs with h
  · rw [mul_one,←sq_abs ((D.card:ℝ)-(T.card:ℝ)*p)]
    exact pow_le_pow_left₀ ht.le h 2
  · simp [sq_nonneg]

end Green51OmissionHyperplaneWindow

#print axioms Green51OmissionHyperplaneWindow.expect_count
#print axioms Green51OmissionHyperplaneWindow.expect_count_square
#print axioms Green51OmissionHyperplaneWindow.count_variance
#print axioms Green51OmissionHyperplaneWindow.count_tail
