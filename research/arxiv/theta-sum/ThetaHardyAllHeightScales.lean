import ThetaHardyInverseWindow
import ThetaHardyBoundaryScales

/-! Coarse coverage and trimmed injectivity hold at every positive limiting aspect ratio. -/
noncomputable section
open Real Filter Topology Finset
namespace Arxiv.«2501.03234».ThetaHardyAllHeightScales
open ThetaHardyInverseWindow ThetaHardyBoundaryScales ThetaHardyThresholdSandwich

variable {ι : Type*} {l : Filter ι} {p H : ι → ℕ} {rho : ℝ}

theorem narrow (P : Tendsto p l atTop) (G : Tendsto H l atTop)
    (r : Tendsto (fun i => (H i:ℝ)/√(p i:ℝ)) l (𝓝 rho)) :
    ∀ᶠ i in l,2*(H i/width (H i))^2<p i := by
  have K := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (slow.1.comp G)
  have z := r.div_atTop K
  filter_upwards [P.eventually_gt_atTop 0,(slow.1.comp G).eventually_gt_atTop 0,
    z.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with i pi k frac
  let A := H i/width (H i)
  have kp : 0<(width (H i):ℝ) := Nat.cast_pos.mpr k
  have rt : 0<√(p i:ℝ) := sqrt_pos.mpr (Nat.cast_pos.mpr pi)
  change (H i:ℝ)/√(p i:ℝ)/width (H i)<1/2 at frac
  rw [div_lt_iff₀ kp,div_lt_iff₀ rt] at frac
  have le : (A:ℝ)*width (H i)≤H i := by exact_mod_cast Nat.div_mul_le_self (H i) (width (H i))
  have small : 2*(A:ℝ)<√(p i:ℝ) := by
    apply (mul_lt_mul_iff_left₀ kp).mp
    nlinarith only [frac,le]
  have sq := mul_self_lt_mul_self (show 0≤2*(A:ℝ) by positivity) small
  rw [mul_self_sqrt (Nat.cast_nonneg _)] at sq
  exact_mod_cast (show 2*(A:ℝ)^2<p i by nlinarith only [sq,sq_nonneg (A:ℝ)])

theorem inverse (P : Tendsto p l atTop) (hr : 0<rho)
    (r : Tendsto (fun i => (H i:ℝ)/√(p i:ℝ)) l (𝓝 rho)) :
    ∀ᶠ i in l,∀ [Fact (p i).Prime],p i%2=1 → covers (p i) (200*H i) ((p i:ℝ)/H i) := by
  let t := 1/(2*rho)
  have ht : 0<t := by dsimp [t];positivity
  filter_upwards [P.eventually (ThetaHardyInverseLabels.original ht),P.eventually_gt_atTop 0,
    r.eventually (lt_mem_nhds (show rho/2<rho by linarith)),
    r.eventually (gt_mem_nhds (show rho<2*rho by linarith))] with i cert pi lo hi inst odd h hh
  have rt : 0<√(p i:ℝ) := sqrt_pos.mpr (Nat.cast_pos.mpr pi)
  change rho/2<(H i:ℝ)/√(p i:ℝ) at lo
  change (H i:ℝ)/√(p i:ℝ)<2*rho at hi
  rw [lt_div_iff₀ rt] at lo
  rw [div_lt_iff₀ rt] at hi
  have hp : 0<(H i:ℝ) := (mul_pos (by positivity : 0<rho/2) rt).trans lo
  have sq := mul_self_sqrt (Nat.cast_nonneg (p i))
  have cut : t*√(p i:ℝ)≤(p i:ℝ)/H i := by
    rw [le_div_iff₀ hp]
    dsimp [t]
    have e := mul_le_mul_of_nonneg_right hi.le rt.le
    have id : (2*rho*√(p i:ℝ))*√(p i:ℝ)=2*rho*(p i:ℝ) := by rw [mul_assoc,sq]
    rw [id] at e
    field_simp
    nlinarith only [e]
  obtain ⟨u,b,hu,hb,c,pr,eq⟩ := cert odd h (mem_filter.mp hh).1 (cut.trans_lt (mem_filter.mp hh).2)
  have gain : 48/t=96*rho := by dsimp [t];field_simp;ring
  rw [gain] at pr
  have bound : ((u*b:ℕ):ℝ)≤200*(H i:ℝ) := by linarith only [pr,lo,hp]
  exact ⟨u,b,hu,hb,c,by exact_mod_cast bound,eq⟩

end Arxiv.«2501.03234».ThetaHardyAllHeightScales
#print axioms Arxiv.«2501.03234».ThetaHardyAllHeightScales.narrow
#print axioms Arxiv.«2501.03234».ThetaHardyAllHeightScales.inverse
