import ThetaHardyThinPairs
import ThetaHardySquareRootCutoff

/-! Natural square roots and logarithmic coordinate cutoffs on the boundary scale. -/
noncomputable section
open Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyBoundaryScales
open ThetaHardyExtremeCutoff ThetaHardyThinPairs ThetaHardyTotalLabelWeight

def width (H : ℕ) : ℕ := ⌊√(logScale H)⌋₊

lemma slow : Tendsto width atTop atTop ∧ Tendsto (fun H => (width H:ℝ)/logScale H) atTop (𝓝 0) := by
  have A : Tendsto (fun H => √(logScale H)) atTop atTop := tendsto_sqrt_atTop.comp ThetaHyperbolaDilation.log_top
  have Z := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop A
  refine ⟨tendsto_nat_floor_atTop.comp A,?_⟩
  apply squeeze_zero' _ _ Z
  · filter_upwards [eventually_gt_atTop 0] with H hi
    exact div_nonneg (Nat.cast_nonneg _) (ThetaHardyTotalLabelWeight.log_pos hi).le
  · filter_upwards [eventually_gt_atTop 0] with H hi
    have pos := ThetaHardyTotalLabelWeight.log_pos hi
    have rt := Real.sqrt_pos.mpr pos
    have q : (width H:ℝ)≤√(logScale H) := Nat.floor_le rt.le
    change (width H:ℝ)/logScale H ≤ 1/√(logScale H)
    rw [div_le_div_iff₀ pos rt,one_mul]
    exact (mul_le_mul_of_nonneg_right q rt.le).trans_eq (Real.mul_self_sqrt pos.le)

variable {ι : Type*} {l : Filter ι} {p H : ι → ℕ} {rho : ℝ}

theorem products (P : Tendsto p l atTop) (r : Tendsto (fun i => (H i:ℝ)/(p i).sqrt) l (𝓝 rho)) :
    Tendsto (fun i => (H i:ℝ)/√(p i:ℝ)) l (𝓝 rho) ∧
    Tendsto (fun i => ((H i:ℝ))^2/p i) l (𝓝 (rho^2)) ∧
    Tendsto (fun i => (H i:ℝ)/p i) l (𝓝 0) ∧
    Tendsto (fun i => (cost (p i):ℝ)*H i/p i) l (𝓝 (4*rho)) := by
  have R := tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp P)
  have A : Tendsto (fun i => ((p i).sqrt:ℝ)/√(p i:ℝ)) l (𝓝 1) := by
    simpa only [Function.comp_def,nat_floor_real_sqrt_eq_nat_sqrt] using (tendsto_nat_floor_div_atTop (R:=ℝ)).comp R
  have m := r.mul A
  rw [mul_one] at m
  have h : Tendsto (fun i => (H i:ℝ)/√(p i:ℝ)) l (𝓝 rho) := by
    apply m.congr'
    filter_upwards [P.eventually_gt_atTop 0] with i pi
    exact div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr (Nat.sqrt_pos.mpr pi).ne')
  have j := h.div_atTop R
  have tiny : Tendsto (fun i => (H i:ℝ)/p i) l (𝓝 0) := by
    apply j.congr
    intro i
    change (H i:ℝ)/√(p i:ℝ)/√(p i:ℝ)=_
    rw [div_div,Real.mul_self_sqrt (Nat.cast_nonneg _)]
  refine ⟨h,(h.pow 2).congr (fun i => by rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]),tiny,?_⟩
  have z := ((A.mul h).const_mul 4).add (tiny.const_mul 2)
  rw [one_mul,mul_zero,add_zero] at z
  apply z.congr
  intro i
  rw [div_mul_div_comm,Real.mul_self_sqrt (Nat.cast_nonneg _)]
  unfold cost
  push_cast
  ring

#print axioms slow
#print axioms products
end Arxiv.«2501.03234».ThetaHardyBoundaryScales
