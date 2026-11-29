import ThetaHardyGeometricMass
import ThetaHardyAtomlessDegrees

/-! A power bound for the concentration function of every high-degree signed Hardy law. -/
noncomputable section
open Filter Topology Real MeasureTheory Set
namespace Arxiv.«2501.03234».ThetaHardyHolderMass
open ThetaHardyFlipConcentration ThetaHardyGeometricMass ThetaHardyFlipTerms ThetaHardyPowerFunction
open ThetaHardyPowerPrimeLaw ThetaProfiniteUnits ThetaHardyAtomlessDegrees ThetaHardyCollisionDegrees

def exponent (d : ℝ) := (3*(1+d))⁻¹

lemma positive {d : ℝ} (hd : 1 ≤ d) : 0<exponent d := by unfold exponent;positivity
lemma base_pos (d : ℝ) : 0<radius d 0 := div_pos (scale_pos (prime 0) _) (by norm_num)

lemma calibrate {d : ℝ} (hd : 1 ≤ d) : ratio d^exponent d=(1/2:ℝ) := by
  have base : (1/8:ℝ)=(1/2:ℝ)^(3:ℝ) := by norm_num
  unfold ratio
  rw [base,←rpow_mul (by positivity),←rpow_mul (by norm_num)]
  rw [show (3:ℝ)*((1+d)*exponent d)=1 by unfold exponent;field_simp]
  simp

lemma zero_radius {d : ℝ} (hd : 1 ≤ d) (t : ℝ) : mass d t 0=0 := by
  apply le_antisymm _ measureReal_nonneg
  apply le_of_tendsto_of_tendsto' (f:=fun _ : ℕ => mass d t 0) tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1))
  intro n
  exact (mono (show 0≤radius d n by exact (div_pos (scale_pos (prime n) _) (by norm_num)).le) d t).trans (geometric hd t n)

theorem bound {d : ℝ} (hd : 1 ≤ d) (t : ℝ) {r : ℝ} (hr : 0≤r) :
    mass d t r ≤ 2*(r/radius d 0)^exponent d := by
  have e := positive hd
  have R := base_pos d
  rcases hr.eq_or_lt with h|hp
  · subst r
    rw [zero_radius hd,zero_div,zero_rpow e.ne',mul_zero]
  have x : 0<r/radius d 0 := div_pos hp R
  by_cases hx : r/radius d 0 ≤ 1
  · have b : 0<ratio d := Real.rpow_pos_of_pos (by norm_num) _
    have b' : ratio d<1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith : 0<1+d)
    obtain ⟨n,lo,hi⟩ := exists_nat_pow_near_of_lt_one x hx b b'
    have H := (mono ((div_le_iff₀ R).mp hi) d t).trans_eq (show mass d t (ratio d^n*radius d 0)=mass d t (radius d 0*ratio d^n) by rw [mul_comm])
    have L := rpow_le_rpow (pow_pos b (n+1)).le lo.le e.le
    rw [←rpow_pow_comm b.le,calibrate hd,pow_succ] at L
    linarith only [H.trans (explicit hd t n),L]
  · have u : 1 ≤ (r/radius d 0)^exponent d := Real.one_le_rpow (le_of_not_ge hx) e.le
    have m : mass d t r≤1 := by simp [mass]
    linarith only [u,m]

theorem outside {d : ℝ} (hd : 1 ≤ d) : d∉exceptional := by
  have singleton (t : ℝ) : haar (mark d ⁻¹' {t})=0 := by
    have eq : (mark d ⁻¹' {t})=event d t 0 := by
      ext x
      simp [event,abs_nonpos_iff,sub_eq_zero]
    rw [eq]
    by_contra h
    exact (ENNReal.toReal_pos h (measure_ne_top _ _)).ne' (zero_radius hd t)
  have hz : haar.prod haar (equalValues d)=0 := by
    apply Measure.measure_prod_null_of_ae_null (ThetaHardyCollisionDegrees.meas (by linarith))
    refine Eventually.of_forall fun x => ?_
    have eq : Prod.mk x ⁻¹' equalValues d=mark d ⁻¹' {mark d x} := by ext y;simp [equalValues,eq_comm]
    change haar (Prod.mk x ⁻¹' equalValues d)=0
    rw [eq,singleton]
  intro he
  have h := he.2
  change 0<(haar.prod haar (equalValues d)).toReal at h
  simp [hz] at h

#print axioms bound
#print axioms outside
end Arxiv.«2501.03234».ThetaHardyHolderMass
