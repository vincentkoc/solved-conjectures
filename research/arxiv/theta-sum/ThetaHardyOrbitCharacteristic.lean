import ThetaHardyOrbitEscape
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A finite characteristic-function contraction from a bounded centered sign witness. -/
noncomputable section
open Finset Real
namespace Arxiv.«2501.03234».ThetaHardyOrbitCharacteristic
open ThetaHardyPrimeOrbitMean ThetaHardyOrbitEscape ThetaHardyCoordinateCovariance

def phaseMean {p : ℕ} (hp : p.Prime) (f : (ZMod p)ˣ → ℝ) : ℂ :=
  ⟨mean hp (fun i => cos (f i)),mean hp (fun i => sin (f i))⟩

lemma square {p : ℕ} (hp : p.Prime) (f : (ZMod p)ˣ → ℝ) :
    ‖phaseMean hp f‖^2=mean hp (fun i => mean hp (fun j => cos (f i-f j))) := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [phaseMean,Real.cos_sub,mean_add,mean_smul]
  have right (g : (ZMod p)ˣ → ℝ) (r : ℝ) : mean hp (fun i => g i*r)=r*mean hp g := by
    simpa only [mul_comm r] using mean_smul hp r g
  rw [right,right]

theorem contraction {p : ℕ} (hp : p.Prime) (f w : (ZMod p)ˣ → ℝ) {c : ℝ} (hc : 0≤c)
    (hw : ∀ i, |w i|=1) (hz : mean hp w=0) (hcorr : c≤ mean hp (fun i => f i*w i))
    (width : ∀ i j, |f i-f j|≤π) :
    ‖phaseMean hp f‖^2≤1-2/π^2*c^2 := by
  have variation (i : (ZMod p)ˣ) : c^2 ≤ mean hp (fun j => (f i-f j)^2) := by
    have pos (j : (ZMod p)ˣ) : 2*c*((f j-f i)*w j)≤(f i-f j)^2+c^2 := by
      have ww : w j^2=1 := by rw [←sq_abs,hw];norm_num
      nlinarith only [sq_nonneg (f j-f i-c*w j),ww,
        show (c*w j)^2=c^2 by rw [mul_pow,ww,mul_one]]
    have H := mean_mono hp pos
    simp only [mean_smul,sub_mul,mean_sub,mean_add,mean_const,hz,mul_zero,sub_zero] at H
    nlinarith only [H,mul_le_mul_of_nonneg_left hcorr hc]
  rw [square]
  apply (mean_mono hp (g:=fun _ => 1-2/π^2*c^2) ?_).trans_eq (mean_const hp _)
  intro i
  have H := mean_mono hp (fun j => Real.cos_le_one_sub_mul_cos_sq (width i j))
  simp only [mean_sub,mean_const,mean_smul] at H
  exact H.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left (variation i) (by positivity)) 1)

#print axioms square
#print axioms contraction
end Arxiv.«2501.03234».ThetaHardyOrbitCharacteristic
