import ThetaPrimitiveLayerMass

/-! Exact leading reciprocal weight of all primitive odd labels below the product cutoff. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyTotalLabelWeight
open ThetaPrimitiveLayerMass ThetaHyperbolaLogMass ThetaHyperbolaDilation
open ThetaHardyExtremeCutoff
open ThetaOddHyperbolaCount (scale)

def W (n : ℕ) := mass (fun _ => 1) n
def logScale (n : ℕ) := 1+log n

lemma log_pos {n : ℕ} (h : 0<n) : 0<logScale n := by
  unfold logScale
  linarith [log_nonneg (show (1:ℝ)≤n by exact_mod_cast h)]

lemma level_log : Tendsto (fun n => level n/logScale n) atTop (𝓝 1) := by
  have d := Real.tendsto_harmonic_sub_log.sub_const 1
  have l := (d.div_atTop log_top).add_const 1
  rw [zero_add] at l
  apply l.congr'
  filter_upwards [eventually_gt_atTop 0] with n h
  change (((harmonic n:ℝ)-log n-1)/(1+log n))+1=level n/logScale n
  have p := (log_pos h).ne'
  unfold logScale at *
  unfold level
  field_simp
  ring

theorem original : Tendsto (fun n => W n/(logScale n)^2) atTop (𝓝 (1/π^2)) := by
  let f : ℕ × ℕ → ℝ := fun _ => 1
  have ct (n : ℕ) : number f n=((labels n).card:ℝ) := by simp [f,number]
  have a : Tendsto (fun n => number f n/scale n) atTop (𝓝 (2/π^2)) := by
    simpa only [ct] using ThetaPrimitiveHyperbolaAsymptotic.normalized
  have he := (transformed (by positivity : (0:ℝ)<2/π^2) a).mul (level_log.pow 2)
  have k : (2/π^2/2)*(1:ℝ)^2=1/π^2 := by ring
  rw [k] at he
  have hsum : Tendsto (fun n => (∑ k∈range n,cell (number f) k)/(logScale n)^2) atTop (𝓝 (1/π^2)) := by
    apply he.congr'
    filter_upwards [level_top.eventually_gt_atTop 0] with n h
    change _/level n^2*(level n/logScale n)^2=_
    rw [div_pow]
    field_simp [h.ne']
  have head : Tendsto (fun n : ℕ => number f n/n/(logScale n)^2) atTop (𝓝 0) := by
    have q := a.div_atTop log_top
    apply q.congr
    intro n
    simp only [scale,logScale,div_eq_mul_inv,mul_inv_rev,←inv_pow]
    ring
  have K := head.add hsum
  rw [zero_add] at K
  apply K.congr
  intro n
  change _=mass f n/(logScale n)^2
  rw [abel,add_div]

#print axioms original
end Arxiv.«2501.03234».ThetaHardyTotalLabelWeight
