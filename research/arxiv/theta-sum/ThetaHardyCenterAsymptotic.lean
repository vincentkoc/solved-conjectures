import ThetaHardyCrossoverQuadrature
import ThetaDiagonalConstant

/-! Exact constant in the asymptotic for the alternating sum of centers. -/
noncomputable section
open Filter Topology Finset Real
namespace Arxiv.«2501.03234».ThetaHardyCenterAsymptotic
open ThetaHardyCrossoverQuadrature ThetaHardyCrossoverRows ThetaHardyOddPowerCenter
open ThetaHardyCrossoverMesh ThetaHardyCrossoverPrimitive ThetaDivisibleDiagonal ThetaDiagonalConstant

def midpoint (N : ℕ) := oddHarmonic N-log (point N)/2
def eulerOdd := (eulerMascheroniConstant+log 2)/2
def shift (d : ℝ) := eulerOdd+eulerMascheroniConstant/(2*d)

lemma part_limit (N : ℕ) {d : ℝ} (hd : 0<d) : Tendsto (fun k => part k d N) atTop (𝓝 (midpoint N)) := by
  have H := (tendsto_finsetSum (range N) (fun n _ => density_limit hd (ge_one n))).sub
    ((primitive_limit hd (ge_one N)).div_const 2)
  have eq : (∑ n∈range N,1/point n)=oddHarmonic N := by simp only [oddHarmonic,point,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,one_div]
  simpa only [eq,part,midpoint] using H

lemma midpoint_limit : Tendsto midpoint atTop (𝓝 eulerOdd) := by
  have grow : Tendsto (fun n : ℕ => 2*(n:ℝ)) atTop atTop := by
    apply tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ)) _ tendsto_natCast_atTop_atTop
    intro n;linarith [Nat.cast_nonneg (α:=ℝ) n]
  have Z := ((tendsto_log_comp_add_sub_log 1).comp grow).div_const 2
  have H := odd_harmonic_constant.sub Z
  rw [zero_div,sub_zero] at H
  apply H.congr'
  filter_upwards with n
  unfold midpoint point
  simp only [Function.comp_apply,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  ring

theorem offset_limit {d : ℝ} (hd : 0<d) : Tendsto (fun k => offset k d) atTop (𝓝 eulerOdd) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have he3 : 0<ε/3 := by linarith
  have small : Tendsto (fun n => 1/point n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop point_grows
  obtain ⟨N,h₁,h₂⟩ := ((small.eventually_lt_const he3).and (Metric.tendsto_nhds.mp midpoint_limit (ε/3) he3)).exists
  filter_upwards [Metric.tendsto_nhds.mp (part_limit N hd) (ε/3) he3] with k hk
  have b := tail k hd N
  have h₃ := dist_triangle (offset k d) (part k d N) eulerOdd
  have h₄ := dist_triangle (part k d N) (midpoint N) eulerOdd
  rw [show dist (offset k d) (part k d N)=offset k d-part k d N by rw [Real.dist_eq,abs_of_nonneg b.1]] at h₃
  linarith only [h₁,h₂,hk,b.2,h₃,h₄]

theorem original {d : ℝ} (hd : 0<d) :
    Tendsto (fun k : ℕ => centerSum k d-log k/(2*d)) atTop (𝓝 (shift d)) := by
  have H := (offset_limit hd).add (Real.tendsto_harmonic_sub_log.div_const (2*d))
  apply H.congr'
  filter_upwards with k
  unfold offset
  ring

#print axioms offset_limit
#print axioms original
end Arxiv.«2501.03234».ThetaHardyCenterAsymptotic
