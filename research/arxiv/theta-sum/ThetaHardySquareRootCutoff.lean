import ThetaHardySharpLargeRowMass

/-! A single cutoff realizes the full logarithmic coefficient immediately below square-root height. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardySquareRootCutoff
open ThetaHardyTotalLabelWeight

def root (n : ℕ) : ℝ := √(n:ℝ)
def window (n : ℕ) : ℝ := root n/log (root n)
def cutoff (n : ℕ) : ℕ := ⌊window n⌋₊

lemma log_slow : Tendsto (fun x : ℝ => log x/x) atTop (𝓝 0) := by
  simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero

theorem scales :
    Tendsto cutoff atTop atTop ∧
    Tendsto (fun n => (cutoff n:ℝ)/n.sqrt) atTop (𝓝 0) ∧
    Tendsto (fun n => logScale (cutoff n)/log n) atTop (𝓝 (1/2)) := by
  have A : Tendsto root atTop atTop := tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have B := tendsto_log_atTop.comp A
  have D := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have X : Tendsto window atTop atTop := by
    have u : Tendsto (fun n => log (root n)/root n) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨log_slow.comp A,?_⟩
      filter_upwards [A.eventually_gt_atTop 1] with n hn
      exact div_pos (Real.log_pos hn) (by linarith)
    change Tendsto (fun n => root n/log (root n)) atTop atTop
    simpa [Function.comp_def] using tendsto_inv_nhdsGT_zero.comp u
  have F : Tendsto (fun n => (cutoff n:ℝ)/window n) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp X
  have G : Tendsto (fun n : ℕ => (n.sqrt:ℝ)/root n) atTop (𝓝 1) := by
    simpa only [root,Function.comp_def,nat_floor_real_sqrt_eq_nat_sqrt] using
      (tendsto_nat_floor_div_atTop (R:=ℝ)).comp A
  have top : Tendsto cutoff atTop atTop := tendsto_nat_floor_atTop.comp X
  refine ⟨top,?_,?_⟩
  · have z := (F.div G (by norm_num : (1:ℝ)≠0)).mul ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop B)
    rw [mul_zero] at z
    apply z.congr'
    filter_upwards [A.eventually_gt_atTop 1] with n hn
    change (((cutoff n:ℝ)/window n)/((n.sqrt:ℝ)/root n))*(1/log (root n))=_
    unfold window
    field_simp [(Real.log_pos hn).ne',(show root n≠0 by linarith)]
  · have j := (((Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp F).const_add 1).div_atTop D
    have y := (tendsto_const_nhds (x:=(1:ℝ))).sub (log_slow.comp B)
    have z := j.add (y.div_const 2)
    norm_num at z
    apply z.congr'
    filter_upwards [A.eventually_gt_atTop 1,top.eventually_gt_atTop 0] with n hn cn
    have rp : 0<root n := by linarith
    have ln := Real.log_pos hn
    have cu : (cutoff n:ℝ)≠0 := Nat.cast_ne_zero.mpr cn.ne'
    have wp : window n≠0 := (div_pos rp ln).ne'
    change (1+log ((cutoff n:ℝ)/window n))/log (n:ℝ)+(1-log (log (root n))/log (root n))/2=_
    rw [log_div cu wp,show log (window n)=log (root n)-log (log (root n)) from log_div rp.ne' ln.ne']
    have r : log (n:ℝ)=2*log (root n) := by rw [root,log_sqrt (Nat.cast_nonneg n)];ring
    rw [logScale,r]
    field_simp [ln.ne']
    ring

#print axioms scales
end Arxiv.«2501.03234».ThetaHardySquareRootCutoff
