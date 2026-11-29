import ThetaPrefixGridMargins

/-! Quantitative grid rounding for a bounded observable constant on the finite ECF cylinders. -/
noncomputable section
open Set MeasureTheory
namespace Arxiv.«2501.03234».ThetaPrefixRounding
open ThetaPrefixGridMargins ThetaPrefixWordMass ThetaPrefixDigitCells ThetaPrefixAlphabetLoss

theorem quadrature_coverage {K t : ℕ} {f Q : ℝ → ℝ} {A h : ℝ}
    (_hA : 0 ≤ A) (hh : 0 ≤ h) (hb : ∀ x, |f x| ≤ A)
    (hc : ∀ (w : Word K t) {x y}, x ∈ (cell w).inside → y ∈ (cell w).inside → f x = f y)
    (hq : ∀ x ∈ Icc (0 : ℝ) 1, x-h ≤ Q x ∧ Q x ≤ x)
    (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable (fun x => f (Q x)) volume 0 1) :
    |(∫ x in (0 : ℝ)..1, f (Q x)) - ∫ x in (0 : ℝ)..1, f x| ≤
      (2*A)*(1-∫ x in (0 : ℝ)..1, coverage K t h x) := by
  have hpoint (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      |f (Q x)-f x| ≤ (2*A)*(1-coverage K t h x) := by
    by_cases existsw : ∃ w : Word K t, x ∈ safe (cell w) h
    · obtain ⟨w,hw⟩ := existsw
      rw [coverage_one hh hw,hc w (rounded hw (hq x hx).1 (hq x hx).2) (inside_of_safe hh hw)]
      simp
    · rw [coverage_zero (not_exists.mp existsw), sub_zero,mul_one]
      exact (abs_sub _ _).trans ((add_le_add (hb _) (hb _)).trans_eq (by ring))
  have hins := (intervalIntegrable_const (c := (1 : ℝ))).sub (coverage_integrable K t h)
  rw [← intervalIntegral.integral_sub hg hf]
  apply (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
  apply (intervalIntegral.integral_mono_on (μ := volume) zero_le_one (hg.sub hf).abs
    (hins.const_mul (2*A)) hpoint).trans
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub intervalIntegrable_const
    (coverage_integrable K t h)]
  simp only [intervalIntegral.integral_const,sub_zero,one_smul]
  exact le_rfl

theorem quadrature {K t : ℕ} (hK : 0 < K) {f Q : ℝ → ℝ} {A h : ℝ}
    (hA : 0 ≤ A) (hh : 0 ≤ h) (hb : ∀ x, |f x| ≤ A)
    (hc : ∀ (w : Word K t) {x y}, x ∈ (cell w).inside → y ∈ (cell w).inside → f x = f y)
    (hq : ∀ x ∈ Icc (0 : ℝ) 1, x-h ≤ Q x ∧ Q x ≤ x)
    (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable (fun x => f (Q x)) volume 0 1) :
    |(∫ x in (0 : ℝ)..1, f (Q x)) - ∫ x in (0 : ℝ)..1, f x| ≤
      (2*A)*((t : ℝ)*(4/3)*cutoff K + ((2*K)^t : ℕ)*h) := by
  exact (quadrature_coverage hA hh hb hc hq hf hg).trans
    (mul_le_mul_of_nonneg_left (uncovered K t hK hh) (by positivity))

#print axioms quadrature

end Arxiv.«2501.03234».ThetaPrefixRounding
