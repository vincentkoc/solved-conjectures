import ThetaHardyPowerPeriods
import ThetaProfiniteUnits
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! A continuous profinite-unit function for each signed Hardy moment of degree above one. -/
noncomputable section
open Finset Filter Real Topology
namespace Arxiv.«2501.03234».ThetaHardyPowerFunction
open ThetaHardyPowerPeriods ThetaProfiniteUnits ThetaPeriodMeans ThetaPrimitiveHardyInjection
open ThetaSignedExtremeSpectrum ThetaHardyExtremeCutoff ThetaHardyPowerTail

def primitive (z : ℕ × ℕ) : Prop := z.1%2=1 ∧ z.2%2=1 ∧ z.1.Coprime z.2
instance (z : ℕ × ℕ) : Decidable (primitive z) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
def window (H : ℕ) := ((range (H+1)) ×ˢ (range (H+1))).filter (fun z => z.1*z.2≤H)
def cylindrical (z : ℕ × ℕ) := cylinder z.2 (fun n => rowSign n z)
def term (d : ℝ) (z : ℕ × ℕ) (x : G) : ℝ :=
  if primitive z then cylindrical z x * weight z^(1+d) else 0
def mark (d : ℝ) (x : G) := ∑' z, term d z x

lemma cut (H : ℕ) : (window H).filter primitive = labels H := by
  ext ⟨u,b⟩
  simp only [spec,window,mem_filter,mem_product,mem_range,primitive]
  omega

lemma window_limit : Tendsto window atTop atTop := by
  apply tendsto_atTop.2
  intro s
  filter_upwards [eventually_ge_atTop (s.sup (fun z : ℕ × ℕ => (z.1+1)*(z.2+1)))] with H h
  rintro ⟨u,b⟩ hz
  have hp := (le_sup (f:=fun z : ℕ × ℕ => (z.1+1)*(z.2+1)) hz).trans h
  change (u+1)*(b+1)≤H at hp
  apply mem_filter.mpr
  exact ⟨mem_product.mpr ⟨mem_range.mpr (by nlinarith only [hp,Nat.zero_le (u*b),Nat.zero_le b]),
    mem_range.mpr (by nlinarith only [hp,Nat.zero_le (u*b),Nat.zero_le u])⟩,
    by nlinarith only [hp,Nat.zero_le u,Nat.zero_le b]⟩

lemma majorant (d : ℝ) (z : ℕ × ℕ) (x : G) : ‖term d z x‖ ≤ weight z^(1+d) := by
  unfold term
  split_ifs
  · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (rpow_nonneg (weight_nonneg _) _)]
    change |rowSign _ _| * _ ≤ _
    rw [abs_sign,one_mul]
  · simpa using rpow_nonneg (weight_nonneg z) (1+d)

theorem continuous_mark {d : ℝ} (hd : 0<d) : Continuous (mark d) := by
  apply continuous_tsum _ (summable_weights hd) (majorant d)
  intro z
  change Continuous (fun x : G => if primitive z then cylindrical z x*weight z^(1+d) else 0)
  by_cases h : primitive z
  · simp only [if_pos h]
    exact (continuous_cylinder z.2 (fun n => rowSign n z)).mul_const _
  · simpa only [if_neg h] using (continuous_const : Continuous (fun _ : G => (0:ℝ)))

lemma finite (H : ℕ) (d : ℝ) (x : G) :
    ∑ z ∈ window H, term d z x = cylinder H (periodic H d) x := by
  unfold term
  rw [← sum_filter,cut]
  unfold cylinder periodic
  apply sum_congr rfl
  rintro ⟨u,b⟩ hz
  have hb := (spec.mp hz).2.1
  have hper := onMod_lift (Nat.dvd_factorial hb.1 le_rfl) (local_period (u,b))
  have h := cylinder_lift (i:=b) (j:=H) hb.2 hper x
  exact congrArg (fun a : ℝ => a*weight (u,b)^(1+d)) h

theorem uniform {d : ℝ} (hd : 0<d) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ H : ℕ in atTop, ∀ x : G, |mark d x-cylinder H (periodic H d) x|<ε := by
  have h := Metric.tendstoUniformly_iff.mp (tendstoUniformly_tsum (summable_weights hd) (majorant d)) ε hε
  filter_upwards [window_limit.eventually h] with H hh x
  simpa only [mark,Real.dist_eq,finite,abs_sub_comm] using hh x

#print axioms continuous_mark
#print axioms uniform
end Arxiv.«2501.03234».ThetaHardyPowerFunction
