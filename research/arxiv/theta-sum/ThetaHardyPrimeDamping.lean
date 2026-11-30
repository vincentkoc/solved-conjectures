import ThetaHardyOrbitCharacteristic
import ThetaHardyPrimeLinearization

/-! Damping a Fourier frequency with one prime-coordinate translation. -/
noncomputable section
open Real Finset
namespace Arxiv.«2501.03234».ThetaHardyPrimeDamping
open ThetaHardyPrimeOrbitMean ThetaHardyOrbitEscape ThetaHardyCoordinateCovariance
open ThetaHardyPrimeOrbitRows ThetaHardyTranslatedRows ThetaProfiniteUnits ThetaHardyPowerFunction
open ThetaHardyOrbitCharacteristic ThetaHardyFlipTerms ThetaHardyPowerPeriods ThetaHardyOrbitDisplacement

def wave (u : ℝ) := Complex.exp ((u:ℂ)*Complex.I)
def cmean {p : ℕ} (hp : p.Prime) (f : (ZMod p)ˣ → ℂ) : ℂ := by
  let : Fact p.Prime := ⟨hp⟩
  exact (((p:ℝ)-1)⁻¹:ℝ) • (∑ v,f v)

lemma phase {p : ℕ} (hp : p.Prime) (f : (ZMod p)ˣ → ℝ) :
    cmean hp (fun v => wave (f v))=phaseMean hp f := by
  let : Fact p.Prime := ⟨hp⟩
  apply Complex.ext
  · simp only [cmean,phaseMean,mean,smul_eq_mul,Complex.smul_re,Complex.re_sum,wave,Complex.exp_ofReal_mul_I_re]
    ring
  · simp only [cmean,phaseMean,mean,smul_eq_mul,Complex.smul_im,Complex.im_sum,wave,Complex.exp_ofReal_mul_I_im]
    ring

theorem damping {d κ : ℝ} (hd : 0<d) (hκ : 0<κ) :
    ∃ (ρ : ℝ) (P : ℕ), 0≤ρ ∧ ρ<1 ∧ ∀ p≥P,∀ hp : p.Prime,∀ (t : ℝ),
      κ≤t*scale p d → 2*budget d*(t*scale p d)≤π → ∀ x : G,
      ‖cmean hp (fun v => wave (t*(mark d (shift hp v*x)-mark d x)))‖≤ρ := by
  obtain ⟨P,hP⟩ := ThetaHardyUniformCorrelation.positive hd
  let ρ := sqrt (1-2/π^2*(κ/2)^2)
  have rlt : ρ<1 := by
    apply (Real.sqrt_lt' zero_lt_one).mpr
    have pos : 0<2/π^2*(κ/2)^2 := by positivity
    linarith
  refine ⟨ρ,max P 3,sqrt_nonneg _,rlt,?_⟩
  intro p h hp t lo hi x
  have hcov := hP p (by omega) hp x
  have ho := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have pos := scale_pos hp d
  have ht : 0≤t := by by_contra! hn; nlinarith only [lo,hκ,mul_neg_of_neg_of_pos hn pos]
  let f (v : (ZMod p)ˣ) := t*(mark d (shift hp v*x)-mark d x)
  let w (v : (ZMod p)ˣ) := test p (shift hp v*x)
  have corr : κ/2≤ mean hp (fun v => f v*w v) := by
    have e (v : (ZMod p)ˣ) : f v*w v=t*(mark d (shift hp v*x)*w v-mark d x*w v) := by unfold f;ring
    simp only [e,mean_smul,mean_sub,w,balanced hp ho,mul_zero,sub_zero]
    change _≤t*covariance hp d x
    linarith only [lo,mul_le_mul_of_nonneg_left hcov.le ht]
  have small (v w' : (ZMod p)ˣ) : |f v-f w'|≤π := by
    rw [show f v-f w'=t*(mark d (shift hp v*x)-mark d (shift hp w'*x)) by unfold f;ring,
      abs_mul,abs_of_nonneg ht]
    have D := abs_sub_le (mark d (shift hp v*x)) (mark d x) (mark d (shift hp w'*x))
    rw [abs_sub_comm (mark d x)] at D
    have B : |mark d (shift hp v*x)-mark d (shift hp w'*x)|≤2*budget d*scale p d := by
      linarith only [D,oscillation hp hd x v,oscillation hp hd x w']
    exact (mul_le_mul_of_nonneg_left B ht).trans (by linarith only [hi])
  rw [phase]
  apply Real.le_sqrt_of_sq_le
  exact contraction hp f w (by positivity) (fun _ => abs_sign _ _) (balanced hp ho x) corr small

#print axioms phase
#print axioms damping
end Arxiv.«2501.03234».ThetaHardyPrimeDamping
