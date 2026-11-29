import ThetaHardyOrbitDisplacement
import ThetaHardyFlipConcentration

/-! Positive covariance prevents the entire prime-coordinate orbit from concentrating in a short interval. -/
noncomputable section
open Finset MeasureTheory Set Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyOrbitEscape
open ThetaHardyPrimeOrbitMean ThetaHardyCoordinateCovariance ThetaHardyOrbitDisplacement ThetaHardyFlipTerms
open ThetaHardyPowerFunction ThetaHardyPrimeOrbitRows ThetaHardyTranslatedRows ThetaProfiniteUnits
open ThetaHardyFlipConcentration ThetaHardyPowerPeriods

lemma mean_add {p : ℕ} (hp : p.Prime) (f g : (ZMod p)ˣ → ℝ) :
    mean hp (fun v => f v+g v)=mean hp f+mean hp g := by
  let : Fact p.Prime := ⟨hp⟩
  simp only [mean,sum_add_distrib,add_div]

lemma mean_sub {p : ℕ} (hp : p.Prime) (f g : (ZMod p)ˣ → ℝ) :
    mean hp (fun v => f v-g v)=mean hp f-mean hp g := by
  let : Fact p.Prime := ⟨hp⟩
  simp only [mean,sum_sub_distrib,sub_div]

def fraction (d : ℝ) := 1-1/(8*budget d)
lemma fraction_pos (d : ℝ) : 0<fraction d := by
  have B := two_le d
  unfold fraction
  have H : 1/(8*budget d)<1 := (div_lt_one (by linarith)).mpr (by linarith)
  linarith
lemma fraction_lt (d : ℝ) : fraction d<1 := by
  have B := two_le d
  exact sub_lt_self _ (one_div_pos.mpr (by linarith))

def markEvent (d t r : ℝ) := (event d t r).indicator (fun _ => (1:ℝ))

theorem pointwise {p : ℕ} (hp : p.Prime) (ho : p%2=1) {d : ℝ} (hd : 0<d) (t r R : ℝ)
    (hr : r ≤ scale p d/4) (hR : r+budget d*scale p d ≤ R)
    (hcov : ∀ x : G,scale p d/2<covariance hp d x) (x : G) :
    mean hp (fun v => markEvent d t r (shift hp v*x)) ≤ fraction d*markEvent d t R x := by
  let f (v : (ZMod p)ˣ) := mark d (shift hp v*x)
  let w (v : (ZMod p)ˣ) := test p (shift hp v*x)
  let I (v : (ZMod p)ˣ) := markEvent d t r (shift hp v*x)
  have hw (v : (ZMod p)ˣ) : |w v|=1 := abs_sign _ _
  have S := scale_pos hp d
  have B := two_le d
  have bd (v : (ZMod p)ˣ) : |f v-mark d x| ≤ budget d*scale p d := oscillation hp hd x v
  by_cases hit : ∃ v : (ZMod p)ˣ,shift hp v*x∈event d t r
  · obtain ⟨v₀,h₀⟩ := hit
    change |f v₀-t| ≤ r at h₀
    have dx : |mark d x-t| ≤ r+budget d*scale p d := by
      have H := abs_sub_le (mark d x) (f v₀) t
      rw [abs_sub_comm (mark d x) (f v₀)] at H
      linarith only [H,bd v₀,h₀]
    have mR : markEvent d t R x=1 := Set.indicator_of_mem (show x∈event d t R from dx.trans hR) _
    have upper (v : (ZMod p)ˣ) : (f v-t)*w v ≤ r+(2*budget d*scale p d)*(1-I v) := by
      have K : (f v-t)*w v ≤ |f v-t| := (le_abs_self _).trans_eq (by rw [abs_mul,hw,mul_one])
      by_cases hv : shift hp v*x∈event d t r
      · rw [show I v=1 from Set.indicator_of_mem hv _,sub_self,mul_zero,add_zero]
        exact K.trans hv
      · rw [show I v=0 from Set.indicator_of_notMem hv _,sub_zero,mul_one]
        have H := abs_sub_le (f v) (mark d x) t
        linarith only [K,H,bd v,dx]
    have H := mean_mono hp upper
    have e : mean hp (fun v => (f v-t)*w v)=covariance hp d x := by
      simp only [sub_mul,mean_sub,mean_smul,w,balanced hp ho,mul_zero,sub_zero,covariance,f]
    rw [e,mean_add,mean_const,mean_smul,mean_sub,mean_const] at H
    have L : scale p d/4 < (2*budget d*scale p d)*(1-mean hp I) := by linarith only [hcov x,H,hr]
    have pp : 0<2*budget d*scale p d := mul_pos (by linarith only [B]) S
    have T := (div_lt_iff₀ pp).mpr
      (L.trans_eq (mul_comm ..))
    have rat : (scale p d/4)/(2*budget d*scale p d)=1/(8*budget d) := by field_simp <;> norm_num
    rw [rat] at T
    rw [mR,mul_one]
    change mean hp I ≤ 1-1/(8*budget d)
    linarith only [T]
  · push Not at hit
    have eq (v : (ZMod p)ˣ) : markEvent d t r (shift hp v*x)=0 := Set.indicator_of_notMem (hit v) _
    simp only [eq,mean_const]
    exact mul_nonneg (fraction_pos _).le (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

#print axioms pointwise
end Arxiv.«2501.03234».ThetaHardyOrbitEscape
