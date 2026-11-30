import ThetaHardyUniformLogSpectrum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Exact summation of a differentiable test against a finite signed height distribution. -/
noncomputable section
open Real Finset Set Filter MeasureTheory
namespace Arxiv.«2501.03234».ThetaHardyLogHeightAbel

def tail {ι : Type*} (s : Finset ι) (x w : ι → ℝ) (t : ℝ) :=
  ∑ i∈s, if t<x i then w i else 0

lemma step_int {a b z : ℝ} {g : ℝ → ℝ} (hg : Continuous g) :
    IntervalIntegrable (fun u => if u<z then g u else 0) volume a b := by
  change IntervalIntegrable ((Iio z).indicator g) volume a b
  exact intervalIntegrable_iff.mpr ((hg.intervalIntegrable a b (μ:=volume)).def'.integrable.indicator measurableSet_Iio)

lemma step {a b z : ℝ} {g : ℝ → ℝ} (zmem : z∈Icc a b) :
    (∫ t in a..b, if t<z then g t else 0)=∫ t in a..z,g t := by
  rw [←intervalIntegral.integral_indicator (f:=g) zmem]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [volume.ae_ne z] with t ne _
  simp only [Set.indicator,Set.mem_ofPred_eq,le_iff_lt_or_eq,ne,or_false]

lemma tail_mul {ι : Type*} (s : Finset ι) (x w : ι → ℝ) (g : ℝ → ℝ) (t : ℝ) :
    tail s x w t*g t=∑ i∈s,w i*(if t<x i then g t else 0) := by
  unfold tail
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  split_ifs <;> simp

lemma tail_int {ι : Type*} (s : Finset ι) (x w : ι → ℝ) {a b : ℝ} {g : ℝ → ℝ} (hg : Continuous g) :
    IntervalIntegrable (fun t => tail s x w t*g t) volume a b := by
  simp_rw [tail_mul]
  have h := IntervalIntegrable.sum s (fun i _ => (step_int (a:=a) (b:=b) (z:=x i) hg).const_mul (w i))
  have eq : (∑ i∈s, fun t : ℝ => w i*(if t<x i then g t else 0)) =
      (fun t : ℝ => ∑ i∈s,w i*(if t<x i then g t else 0)) := by
    funext t
    rw [Finset.sum_apply]
  rw [←eq]
  exact h

theorem identity {ι : Type*} (s : Finset ι) (x w : ι → ℝ) {a b : ℝ}
    (inside : ∀ i∈s,x i∈Icc a b) {f g : ℝ → ℝ} (hg : Continuous g)
    (D : ∀ t,HasDerivAt f (g t) t) :
    (∑ i∈s,w i*f (x i))=f a*(∑ i∈s,w i)+(∫ t in a..b,tail s x w t*g t) := by
  have integrable (i : ι) : IntervalIntegrable (fun t => w i*(if t<x i then g t else 0)) volume a b :=
    (step_int hg).const_mul _
  simp_rw [tail_mul]
  rw [intervalIntegral.integral_finsetSum (fun i _ => integrable i),mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [intervalIntegral.integral_const_mul,step (inside i hi),intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => D t) (hg.intervalIntegrable _ _)]
  ring

end Arxiv.«2501.03234».ThetaHardyLogHeightAbel
#print axioms Arxiv.«2501.03234».ThetaHardyLogHeightAbel.identity
