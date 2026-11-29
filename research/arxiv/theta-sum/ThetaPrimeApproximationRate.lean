import ThetaDiagonalThirdSign
import ThetaSublinearRectangle

/-! Accuracy of the sublinear integer rectangle at the balanced elementary exponents. -/
namespace Arxiv.«2501.03234».ThetaPrimeApproximationRate
open Filter Real ThetaDiagonalConstant ThetaDivisibleDiagonal ThetaSublinearRectangle
open ThetaReciprocalCutoff ThetaRectangleScales ThetaIntegerRectangle ThetaArithmeticRectangle
noncomputable section

theorem small_diagonal : ∀ᶠ p : ℕ in atTop,
    |divisibleDiagonal p/p-log (p:ℝ)/2-diagonalConstant|≤(p:ℝ)^(-1/4:ℝ) := by
  filter_upwards [ThetaDiagonalThirdSign.eventual_gap,eventually_gt_atTop (1:ℕ)] with p hg hp
  have hp' : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
  have h₁ : 1≤(p:ℝ) := by exact_mod_cast (show 1≤p by omega)
  have h : |divisibleDiagonal p-p*log (p:ℝ)/2-diagonalConstant*p|≤1 := by
    rw [abs_le];constructor <;> linarith only [hg.1,hg.2]
  have he : divisibleDiagonal p/p-log (p:ℝ)/2-diagonalConstant =
      (divisibleDiagonal p-p*log (p:ℝ)/2-diagonalConstant*p)/p := by field_simp
  rw [he,abs_div,abs_of_pos hp']
  apply (div_le_div_of_nonneg_right h hp'.le).trans
  rw [one_div,←rpow_neg_one]
  exact rpow_le_rpow_of_exponent_le h₁ (by norm_num)

theorem normalized {η : ℝ} (hη : 0<η) : ∀ᶠ p : ℕ in atTop,p.Prime → _root_.Odd p →
    |(S p:ℝ)/p-fixedModel (5/6) (1/12) p|≤32*(p:ℝ)^(-1/12+η) := by
  filter_upwards [small_diagonal,ThetaRectanglePrimeBound.balanced hη,eventually_gt_atTop (1:ℕ)] with p hD hR hp
  intro hprime ho
  have hr := hR hprime ho
  have hp' : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
  have h₁ : 1≤(p:ℝ) := by exact_mod_cast (show 1≤p by omega)
  let J := cutoff p (5/6)
  let K := cutoff p (1/12)
  let E := (p:ℝ)^(-1/12+η)
  let d := 8/π^2
  have hd : 0≤d := by dsimp [d];positivity
  have hd' : d≤1 := by dsimp [d];rw [div_le_one (by positivity)];nlinarith [pi_gt_three,sq_nonneg (π-3)]
  have hD' : |divisibleDiagonal p/p-log (p:ℝ)/2-diagonalConstant|≤E :=
    hD.trans (rpow_le_rpow_of_exponent_le h₁ (by linarith))
  have hc := cells hp (by norm_num : (0:ℝ)≤5/6) (by norm_num) (by norm_num : (0:ℝ)≤1/12) (by norm_num)
  rw [Nat.cast_mul] at hc
  have hF : |(rational p J K:ℝ)-(evaluate p J K:ℝ)/p|≤E := by
    rw [evaluate_eq]
    apply (rounding (by omega) J K).trans
    apply (div_le_div_of_nonneg_right hc hp'.le).trans
    rw [←rpow_sub_one hp'.ne']
    apply rpow_le_rpow_of_exponent_le h₁
    linarith only [hη]
  have hF' := (mul_le_mul_of_nonneg_left hF hd).trans (mul_le_of_le_one_left (rpow_nonneg hp'.le _) hd')
  rw [←abs_of_nonneg hd,←abs_mul] at hF'
  let r := ThetaRectanglePrimeBound.residual p J K
  change |r|≤30*E at hr
  have he : (S p:ℝ)/p-fixedModel (5/6) (1/12) p=r+
      (divisibleDiagonal p/p-log (p:ℝ)/2-diagonalConstant)+d*((rational p J K:ℝ)-(evaluate p J K:ℝ)/p) := by
    dsimp [fixedModel,r,ThetaRectanglePrimeBound.residual,J,K,d]
    ring
  rw [he]
  apply ((abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add hr hD')) hF')).trans
  change 30*E+E+E≤32*E
  linarith

theorem original {η : ℝ} (hη : 0<η) : ∀ᶠ p : ℕ in atTop,p.Prime → _root_.Odd p →
    |(S p:ℝ)-p*fixedModel (5/6) (1/12) p|≤32*(p:ℝ)^(11/12+η) := by
  filter_upwards [normalized hη] with p H
  intro hp ho
  have hp' : 0<(p:ℝ) := by exact_mod_cast hp.pos
  have h := mul_le_mul_of_nonneg_right (H hp ho) hp'.le
  have he : 32*(p:ℝ)^(-1/12+η)*p=32*(p:ℝ)^(11/12+η) := by
    rw [mul_assoc,←rpow_add_one hp'.ne',show -1/12+η+1=11/12+η by ring]
  rw [he,←abs_of_pos hp',←abs_mul] at h
  simp only [abs_of_pos hp'] at h
  calc _ = |((S p:ℝ)/p-fixedModel (5/6) (1/12) p)*(p:ℝ)| := by
         congr 1
         field_simp
       _ ≤ _ := h


/-- A two-sided sign test from the single retained integer. -/
theorem sign_test {η : ℝ} (hη : 0<η) : ∀ᶠ p : ℕ in atTop,p.Prime → _root_.Odd p →
    let T : ℝ := evaluate p (cutoff p (5/6)) (cutoff p (1/12))
    let center := -(π^2/8)*(p:ℝ)*(log p/2+diagonalConstant)
    let margin := 4*π^2*(p:ℝ)^(11/12+η)
    (center+margin<T → 0<S p) ∧ (T<center-margin → S p<0) := by
  filter_upwards [original hη] with p H
  intro hp ho
  let T : ℝ := evaluate p (cutoff p (5/6)) (cutoff p (1/12))
  let C := -(π^2/8)*(p:ℝ)*(log p/2+diagonalConstant)
  let R := 4*π^2*(p:ℝ)^(11/12+η)
  have hp' : 0<(p:ℝ) := by exact_mod_cast hp.pos
  have hd : 0<π^2/8 := by positivity
  have he : π^2/8*((S p:ℝ)-p*fixedModel (5/6) (1/12) p)=(π^2/8)*(S p:ℝ)-(T-C) := by
    dsimp only [T,C,fixedModel];field_simp;ring
  have ha := mul_le_mul_of_nonneg_left (H hp ho) hd.le
  have hx : |(π^2/8)*(S p:ℝ)-(T-C)|≤R := by
    rw [←he,abs_mul,abs_of_pos hd]
    exact ha.trans_eq (by dsimp only [R];ring)
  change (C+R<T → 0<S p) ∧ (T<C-R → S p<0)
  constructor
  · intro h
    have hh : 0<(π^2/8)*(S p:ℝ) := by linarith only [(abs_le.mp hx).1,h]
    exact_mod_cast ((mul_pos_iff_of_pos_left hd).mp hh)
  · intro h
    have hh : (π^2/8)*(S p:ℝ)<0 := by linarith only [(abs_le.mp hx).2,h]
    by_contra! hnon
    have hv := mul_nonneg hd.le (show 0≤(S p:ℝ) by exact_mod_cast hnon)
    linarith only [hv,hh]

#print axioms sign_test

#print axioms original
end
end Arxiv.«2501.03234».ThetaPrimeApproximationRate
