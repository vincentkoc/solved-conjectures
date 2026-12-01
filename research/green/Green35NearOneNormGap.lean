import Green35CircularExponentialMoment
import Green35RenyiDualEstimate
import Green35SemicircleExtremizer

/-! A uniform finite-exponent lower bound on the autoconvolution norm in Green 35. -/

namespace Green35NearOneNormGap

open MeasureTheory Real Green35ConvolutionFourierGap Green35SemicircleDualPolynomial
open scoped ENNReal Convolution

theorem density_bound {g : ℝ → ℝ} (hi : Integrable g) (hg : ∀ x, 0 ≤ g x)
    (hm : ∫ x, g x = 1) (hs : Function.support g ⊆ Set.Icc (0:ℝ) 2)
    {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 ≤ a) (hcoef : a ≤ ‖charFun (law g) (π*k)‖)
    {p : ℝ} (hp : 1 < p) :
    ENNReal.ofReal (Real.exp ((1-1/p)*(a^2-Real.log 2))) ≤ eLpNorm g (ENNReal.ofReal p) := by
  by_cases hfin : eLpNorm g (ENNReal.ofReal p) = ⊤
  · simp [hfin]
  have hp₀ : 0 < p := lt_trans zero_lt_one hp
  let q := Real.conjExponent p
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hq : 0 < q := hpq.symm.pos
  have hinv : 1-1/p = 1/q := by
    have h := (Real.holderConjugate_iff.mp hpq).2
    simp only [one_div] at h ⊢
    linarith
  let s := 2*a
  let J := Set.Icc (0:ℝ) 2
  let μ := volume.restrict J
  have : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (volume.restrict (Set.Icc (0:ℝ) 2)))
  have : IsProbabilityMeasure (law g) := probability hi hg hm
  have hmem : MemLp g (ENNReal.ofReal p) volume :=
    ⟨hi.aestronglyMeasurable, lt_top_iff_ne_top.mpr hfin⟩
  obtain ⟨phase,hphase⟩ := Green35RenyiDualEstimate.exp_test (law g) (π*k) (s/q)
  let V := fun x : ℝ => Real.cos (π*k*x+phase)
  let T := fun x : ℝ => Real.exp ((s/q)*V x)
  have hT (x : ℝ) : 0 ≤ T x := (Real.exp_pos _).le
  have hsq : 0 ≤ s/q := div_nonneg (mul_nonneg (by norm_num) ha) hq.le
  have hTm : MemLp T (ENNReal.ofReal q) μ :=
    MemLp.of_bound (by dsimp [T,V]; fun_prop) (Real.exp (s/q))
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (hT x)]
        apply Real.exp_le_exp.mpr
        simpa using mul_le_mul_of_nonneg_left (Real.cos_le_one (π*k*x+phase)) hsq)
  have htilt : Real.exp ((s/q)*a) ≤ ∫ x, g x * T x ∂μ := by
    calc
      _ ≤ Real.exp ((s/q)*‖charFun (law g) (π*k)‖) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcoef hsq)
      _ ≤ ∫ x, T x ∂law g := hphase
      _ = ∫ x, g x*T x := by
        rw [law, integral_withDensity_eq_integral_toReal_smul₀
          hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _]
        simp_rw [ENNReal.toReal_ofReal (hg _), smul_eq_mul]
      _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        have hz : g x = 0 := by by_contra hn; exact hx (hs hn)
        simp [hz]).symm
  have hmgf : (∫ x, T x ^ q ∂μ) ≤ 2*Real.exp (s^2/4) := by
    have he (x : ℝ) : T x ^ q = Real.exp (s*V x) := by
      dsimp only [T]
      rw [← Real.exp_mul]
      congr 1
      field_simp
    simp_rw [he]
    change (∫ x in Set.Icc (0:ℝ) 2, Real.exp (s*V x)) ≤ _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤2)]
    exact Green35CircularExponentialMoment.interval_bound hk s phase
  let A := (∫ x, g x ^ p ∂μ) ^ (1/p)
  have ham : 0 ≤ A := Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (hg x) _) _
  have holder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Filter.Eventually.of_forall hg) (Filter.Eventually.of_forall hT) (hmem.mono_measure
      (show μ ≤ volume from Measure.restrict_le_self)) hTm
  have bound : Real.exp ((s/q)*a) ≤ A * (2*Real.exp (s^2/4)) ^ (1/q) :=
    (htilt.trans holder).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (integral_nonneg fun x => Real.rpow_nonneg (hT x) _) hmgf (by positivity)) ham)
  have htwo : (2:ℝ)*Real.exp (s^2/4) = Real.exp (Real.log 2 + s^2/4) := by
    rw [Real.exp_add, Real.exp_log (by norm_num : (0:ℝ)<2)]
  rw [htwo, ← Real.exp_mul] at bound
  have hlow : Real.exp ((1-1/p)*(a^2-Real.log 2)) ≤ A := by
    apply (le_of_mul_le_mul_right (a := Real.exp ((Real.log 2+s^2/4)*(1/q))) _ (Real.exp_pos _))
    rw [← Real.exp_add, hinv]
    have hex : (1/q)*(a^2-Real.log 2)+(Real.log 2+s^2/4)*(1/q) = (s/q)*a := by
      dsimp [s]
      ring
    rwa [hex]
  refine (ENNReal.ofReal_le_ofReal hlow).trans ?_
  have hnorm := (hmem.mono_measure (show μ ≤ volume from Measure.restrict_le_self)).eLpNorm_eq_integral_rpow_norm
    (ENNReal.ofReal_ne_zero_iff.mpr hp₀) ENNReal.ofReal_ne_top
  simp_rw [ENNReal.toReal_ofReal hp₀.le, Real.norm_of_nonneg (hg _)] at hnorm
  rw [show ENNReal.ofReal A = eLpNorm g (ENNReal.ofReal p) μ by simpa [A,one_div] using hnorm.symm]
  exact eLpNorm_mono_measure g Measure.restrict_le_self

theorem lower {p : ℝ} (hp : 1 < p) :
    ENNReal.ofReal (Real.exp ((1-1/p)*(bias^4-Real.log 2))) ≤ Green35.c (ENNReal.ofReal p) := by
  apply le_sInf
  rintro r ⟨f,hf,rfl⟩
  obtain ⟨k,hk,hc⟩ := witness hf
  have hk₀ : 0 < k := by fin_cases hk <;> decide
  simpa only [← pow_mul, Nat.reduceMul] using density_bound (convolution_integrable hf.1)
    (convolution_nonneg hf.2.1) (convolution_mass hf) (convolution_support hf)
    hk₀ (sq_nonneg bias) hc hp

theorem multiplicative_lower {p : ℝ} (hp : 1 < p) :
    ENNReal.ofReal ((2:ℝ)^(1/p-1)*Real.exp ((1-1/p)*bias^4)) ≤ Green35.c (ENNReal.ofReal p) := by
  have h : (2:ℝ)^(1/p-1)*Real.exp ((1-1/p)*bias^4) =
      Real.exp ((1-1/p)*(bias^4-Real.log 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), ← Real.exp_add]
    congr 1
    ring
  rw [h]
  exact lower hp

theorem strict_gain {p : ℝ} (hp : 1 < p) :
    ENNReal.ofReal ((2:ℝ)^(1/p-1)) < Green35.c (ENNReal.ofReal p) := by
  have hpos : 0 < 1-1/p := sub_pos.mpr ((div_lt_one (lt_trans zero_lt_one hp)).mpr hp)
  have hfac : 1 < Real.exp ((1-1/p)*bias^4) :=
    Real.one_lt_exp_iff.mpr (mul_pos hpos (pow_pos positive _))
  apply lt_of_lt_of_le _ (multiplicative_lower hp)
  apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le).mpr
  simpa using mul_lt_mul_of_pos_left hfac (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) (1/p-1))

end Green35NearOneNormGap
