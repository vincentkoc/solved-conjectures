import ThetaHardyUniformBlocks
import ThetaHardyMaximalRate

/-! Uniform all-order recovery on a single Haar-full set, with a random coefficient having finite third moment. -/
noncomputable section
open Finset Filter Topology Real MeasureTheory
namespace Arxiv.«2501.03234».ThetaHardySimultaneousRecovery
open ThetaHardyProductIncrements ThetaHardyRawExtrapolation ThetaHardyRawBinomial ThetaHardyUniformBlocks
open ThetaHardyBinomialWeights ThetaHardyDegreeSpacing ThetaHardyEndpointBlocks ThetaHardyEndpointDenominators
open ThetaHardyBinomialSamples ThetaProfiniteUnits ThetaHardyEndpointPowerSaving

def constant (b : ℝ) (r : ℕ) := (coeff r)^r*(1+∑' i,shell b r i)

lemma shell_nn (b : ℝ) (r i : ℕ) : 0≤ shell b r i := by unfold shell;exact mul_nonneg (by positivity) (pow_nonneg (ratio_pos b).le _)
lemma const_pos {r : ℕ} (hr : 0<r) (b : ℝ) : 0<constant b r :=
  mul_pos (pow_pos (coeff_pos hr) _) (add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg (shell_nn b r)))

theorem deterministic {r k : ℕ} (hr : 0<r) (hk : r≤k) {d b A : ℝ} (hd : 0<d) (hb : 0<b) (hn : 0≤A)
    {x : G} {y : ℝ} (H : ∀ n : ℕ,0<n → |raw n x-y|≤A*(n:ℝ)^(-b)) :
    |model k d x-y|≤A*constant b r*spacing k d^r := by
  have kp := hr.trans_le hk
  have sp : 0<spacing k d := div_pos hd (ThetaHardyUniformLoss.log_pos_at kp)
  have bound (j : ℕ) : |finite k d (level j) x-y|≤A*ratio b^j+A*constant b r*spacing k d^r := by
    rw [by_parts kp d x y (level_pos j)]
    apply (abs_add_le ..).trans
    apply add_le_add
    · rw [abs_mul,abs_of_nonneg (bounded hd.le (level_pos j) k).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (bounded hd.le (level_pos j) k).2).trans
        ((H _ (level_pos j)).trans (mul_le_mul_of_nonneg_left (decay hb le_rfl) hn))
    · apply (initial_segment hr hk hd hb hn H j).trans
      have v := ((geom hb r).sum_le_tsum (range j) (fun i _ => shell_nn b r i)).trans (le_add_of_nonneg_left zero_le_one)
      apply (mul_le_mul_of_nonneg_left v (mul_nonneg hn (pow_nonneg (mul_pos (coeff_pos hr) sp).le r))).trans_eq
      unfold constant;rw [mul_pow];ring
  have L := (((ThetaHardyRawBinomial.limit k hd x).comp level_top).sub_const y).abs
  have R := ((tendsto_pow_atTop_nhds_zero_of_lt_one (ratio_pos b).le (ratio_lt hb)).const_mul A).add_const
    (A*constant b r*spacing k d^r)
  exact le_of_tendsto_of_tendsto' L (by simpa only [mul_zero,zero_add] using R) bound

theorem simultaneous {b : ℝ} (hb : 0<b) (h : 3*b<2*saving) :
    ∃ A : G → ℝ,(∀ x,0≤A x) ∧ Integrable (fun x => A x^3) haar ∧
      ∀ᵐ x ∂haar,∀ (r k : ℕ),0<r → r≤k → ∀ d : ℝ,0<d →
        |model k d x-endpoint x|≤A x*constant b r*spacing k d^r := by
  obtain ⟨A,a,i,H⟩ := ThetaHardyMaximalRate.envelope hb h
  exact ⟨A,a,i,H.mono (fun x hx r k hr hk d hd => deterministic hr hk hd hb (a x) hx)⟩

theorem all_schedules : ∀ᵐ x ∂haar,∀ (k : ℕ → ℕ) (d : ℕ → ℝ),
    (∀ i,0<k i) → (∀ i,0<d i) → Tendsto (fun i => spacing (k i) (d i)) atTop (𝓝 0) →
      Tendsto (fun i => model (k i) (d i) x) atTop (𝓝 (endpoint x)) := by
  obtain ⟨A,_,_,H⟩ := simultaneous (b:=1/100) (by norm_num) (by norm_num [saving])
  filter_upwards [H] with x hx
  intro k d hk hd L
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) (by simpa only [mul_zero] using L.const_mul (A x*constant (1/100) 1))
  simpa only [pow_one,Real.norm_eq_abs] using hx 1 (k i) (by decide) (hk i) (d i) (hd i)

#print axioms deterministic
#print axioms simultaneous
#print axioms all_schedules
end Arxiv.«2501.03234».ThetaHardySimultaneousRecovery
