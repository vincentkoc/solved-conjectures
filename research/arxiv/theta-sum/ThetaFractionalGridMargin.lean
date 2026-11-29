import ThetaPrefixCylinderMoment
import ThetaPrefixRounding

/-! Fractional cylinder lengths bound the cost of thin grid margins independently of the alphabet. -/
noncomputable section
open Set Finset Filter Topology Real MeasureTheory
namespace Arxiv.«2501.03234».ThetaFractionalGridMargin
open ThetaPrefixDigitCells ThetaPrefixWordMass ThetaPrefixGridMargins ThetaPrefixAlphabetLoss ThetaPrefixCylinderMoment

private lemma split_length (δ : ℝ) {x : ℝ} (hx : 0 < x) : x^δ*x^(1-δ) = x := by
  rw [← Real.rpow_add hx]
  rw [show δ+(1-δ) = 1 by ring,Real.rpow_one]

lemma cell_loss (δ : ℝ) (hδ : 0 ≤ δ) (hs : δ ≤ 1) (I : Cell) {h : ℝ} (hh : 0 < h) :
    len I ≤ (∫ x in (0 : ℝ)..1, mark I h x) + h^δ*(len I)^(1-δ) := by
  rw [mark_integral I hh.le]
  have hl : 0 < len I := sub_pos.mpr I.ordered
  have h₁ : edge I h-I.lo ≤ h := by unfold edge; linarith [min_le_left (I.lo+h) I.hi]
  have h₂ : edge I h-I.lo ≤ len I := by unfold edge len; linarith [min_le_right (I.lo+h) I.hi]
  have hm : edge I h-I.lo ≤ h^δ*(len I)^(1-δ) := by
    rcases le_total h (len I) with small|large
    · exact h₁.trans ((split_length δ hh).ge.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hh.le small (sub_nonneg.mpr hs)) (by positivity)))
    · exact h₂.trans ((split_length δ hl).ge.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hl.le large (hδ)) (by positivity)))
  unfold len at *
  linarith

theorem uncovered_of_moment {δ V : ℝ} (hδ : 0 ≤ δ) (hs : δ ≤ 1) (K t : ℕ)
    (hmom : (∑ w : Word K t, (len (cell w))^(1-δ)) ≤ V) (hK : 0 < K) {h : ℝ} (hh : 0 < h) :
    1 - (∫ x in (0 : ℝ)..1, coverage K t h x) ≤
      (t : ℝ)*(4/3)*cutoff K + h^δ*V := by
  have hsum := sum_le_sum (s := univ) (fun (w : Word K t) _ => cell_loss δ hδ hs (cell w) hh)
  rw [sum_add_distrib,← mul_sum] at hsum
  have hj := total_length K t
  change (∑ w : Word K t, len (cell w)) = _ at hj
  rw [hj] at hsum
  have hm := mul_le_mul_of_nonneg_left hmom (show 0 ≤ h^δ by positivity)
  unfold coverage
  rw [intervalIntegral.integral_finsetSum (fun w _ => mark_integrable (cell w) h)]
  linarith only [loss K t hK,hsum,hm]

theorem quadrature_of_moment {t : ℕ} {δ V : ℝ} (hδ : 0 ≤ δ) (hs : δ ≤ 1)
    (hmom : ∀ K : ℕ, (∑ w : Word K t, (len (cell w))^(1-δ)) ≤ V) {f Q : ℝ → ℝ} {A h : ℝ}
    (hA : 0 ≤ A) (hh : 0 < h) (hb : ∀ x, |f x| ≤ A)
    (hc : ∀ K : ℕ, ∀ (w : Word K t) {x y}, x ∈ (cell w).inside → y ∈ (cell w).inside → f x = f y)
    (hq : ∀ x ∈ Icc (0 : ℝ) 1, x-h ≤ Q x ∧ Q x ≤ x)
    (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable (fun x => f (Q x)) volume 0 1) :
    |(∫ x in (0 : ℝ)..1, f (Q x)) - ∫ x in (0 : ℝ)..1, f x| ≤
      (2*A)*(h^δ*V) := by
  have ht : Tendsto (fun K : ℕ => 2*(K : ℝ)+1) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : 0 < (2 : ℝ))).atTop_add tendsto_const_nhds
  have hc0 : Tendsto cutoff atTop (𝓝 0) := tendsto_inv_atTop_zero.comp ht
  have he := ((hc0.const_mul ((t : ℝ)*(4/3))).add_const (h^δ*V)).const_mul (2*A)
  simp only [mul_zero,zero_add] at he
  apply ge_of_tendsto he
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with K hK
  exact (ThetaPrefixRounding.quadrature_coverage hA hh.le hb (hc K) hq hf hg).trans
    (mul_le_mul_of_nonneg_left (uncovered_of_moment hδ hs K t (hmom K) hK hh) (by positivity))

theorem uncovered (K t : ℕ) (hK : 0 < K) {h : ℝ} (hh : 0 < h) :
    1 - (∫ x in (0 : ℝ)..1, coverage K t h x) ≤
      (t : ℝ)*(4/3)*cutoff K + h^(1/4 : ℝ)*factor^t := by
  apply uncovered_of_moment (δ := 1/4) (by norm_num) (by norm_num) K t _ hK hh
  convert moment K t using 1 <;> norm_num

theorem quadrature {t : ℕ} {f Q : ℝ → ℝ} {A h : ℝ}
    (hA : 0 ≤ A) (hh : 0 < h) (hb : ∀ x, |f x| ≤ A)
    (hc : ∀ K : ℕ, ∀ (w : Word K t) {x y}, x ∈ (cell w).inside → y ∈ (cell w).inside → f x = f y)
    (hq : ∀ x ∈ Icc (0 : ℝ) 1, x-h ≤ Q x ∧ Q x ≤ x)
    (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable (fun x => f (Q x)) volume 0 1) :
    |(∫ x in (0 : ℝ)..1, f (Q x)) - ∫ x in (0 : ℝ)..1, f x| ≤
      (2*A)*(h^(1/4 : ℝ)*factor^t) := by
  apply quadrature_of_moment (δ := 1/4) (by norm_num) (by norm_num) _ hA hh hb hc hq hf hg
  intro K
  convert moment K t using 1 <;> norm_num

#print axioms uncovered
#print axioms quadrature
end Arxiv.«2501.03234».ThetaFractionalGridMargin
