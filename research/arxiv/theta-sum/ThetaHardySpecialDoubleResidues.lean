import ThetaHardyDescendingTriangle
import ThetaHardyPrimitivePairResidue

/-! Exact quadratic coefficients for the two exceptional profiles along the positive real axis. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardySpecialDoubleResidues
open ThetaHardyPrimitivePairMass ThetaHardyPowerReflection ThetaHardyPowerFunction ThetaHardyDescendingTriangle

def constant : ℝ := 1/π^2
lemma constant_pos : 0<constant := by unfold constant;positivity

lemma distance {d : ℝ} (hd : 0<d) : |mark d 1-mass d/2|≤5*center d+1/2 := by
  rw [ThetaHardyIdentityTriangles.identity hd]
  apply (abs_sub ..).trans
  norm_num
  exact total hd

lemma small : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds

theorem normalized_gap :
    Tendsto (fun d : ℝ => d^2*(mark d 1-mass d/2)) (𝓝[>] 0) (𝓝 0) := by
  have h := ((small.mul ThetaHardyPowerCenter.residue).const_mul 5).add ((small.pow 2).div_const 2)
  have v : Tendsto (fun d : ℝ => d^2*(5*center d+1/2)) (𝓝[>] 0) (𝓝 0) := by
    convert h using 1
    · funext d;ring
    · norm_num
  apply squeeze_zero_norm' _ v
  filter_upwards [self_mem_nhdsWithin] with d hd
  change 0<d at hd
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg d)]
  exact mul_le_mul_of_nonneg_left (distance hd) (sq_nonneg d)

theorem positive : Tendsto (fun d : ℝ => d^2*mark d 1) (𝓝[>] 0) (𝓝 constant) := by
  have h := normalized_gap.add (ThetaHardyPrimitivePairResidue.residue.div_const 2)
  convert h using 1
  · funext d;ring
  · unfold constant
    congr 1
    ring

theorem negative : Tendsto (fun d : ℝ => d^2*mark d opposite) (𝓝[>] 0) (𝓝 (-constant)) := by
  have h := ((small.mul ThetaHardyPowerCenter.residue).const_mul 2).sub positive
  simp only [zero_mul,mul_zero,zero_sub] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with d hd
  change 0<d at hd
  have e := reflect hd (1:ThetaProfiniteUnits.G)
  rw [mul_one] at e
  rw [e]
  ring

#print axioms normalized_gap
#print axioms positive
#print axioms negative
end Arxiv.«2501.03234».ThetaHardySpecialDoubleResidues
