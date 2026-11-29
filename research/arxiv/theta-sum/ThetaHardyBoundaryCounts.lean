import ThetaHardyBoundaryWindow
import ThetaPrimitiveHyperbolaAsymptotic

/-! Sharp fixed-denominator tail counts when the threshold is a fixed multiple of square-root size. -/
noncomputable section
open Filter Real Topology Finset
namespace Arxiv.«2501.03234».ThetaHardyBoundaryCounts
open ThetaHardyExtremeCutoff ThetaHardyThresholdSandwich ThetaHardyMovingBudget
open ThetaHardyBoundaryErrors ThetaHardyBoundaryScales ThetaHyperbolaDilation
open ThetaOddHyperbolaCount (scale)

theorem original {ι : Type*} {l : Filter ι} {p H : ι → ℕ} {rho : ℝ}
    (pr : ∀ᶠ i in l,(p i).Prime ∧ p i%2=1) (P : Tendsto p l atTop) (hH : Tendsto H l atTop)
    (hr : rho<1/4) (r : Tendsto (fun i => (H i:ℝ)/(p i).sqrt) l (𝓝 rho)) :
    Tendsto (fun i => ((above (p i) ((p i:ℝ)/H i)).card:ℝ)/scale (H i)) l (𝓝 (2/π^2)) := by
  have margin : 0<1-4*rho := by linarith
  obtain ⟨b,hb⟩ := exists_nat_gt (1/(1-4*rho))
  have bp : (0:ℝ)<b := (div_pos one_pos margin).trans hb
  have bpos := Nat.cast_pos.mp bp
  have gap : 4*rho+1/b<1 := by
    have j := (div_lt_iff₀ margin).mp hb
    rw [add_comm,←lt_sub_iff_add_lt,div_lt_iff₀ bp]
    nlinarith only [j]
  obtain ⟨_,_,tiny,rough⟩ := products P r
  have G := (rough.add_const (1/(b:ℝ))).eventually (gt_mem_nhds gap)
  have B := tiny.const_mul (b:ℝ)
  rw [mul_zero] at B
  have V := vanishing P hH r b
  let F := fun i => err (p i) (H i) b
  let L := fun i => inner (H i) (F i)
  let U := fun i => ThetaHardyMovingBudget.outer (H i) (F i)
  obtain ⟨a,d⟩ := ThetaHardyMovingBudget.ratios hH V.1
  have common {U : ι → ℕ} (u : Tendsto (fun i => (U i:ℝ)/H i) l (𝓝 1)) :
      Tendsto U l atTop ∧ Tendsto (fun i => ((labels (U i)).card:ℝ)/scale (H i)) l (𝓝 (2/π^2)) := by
    have ⟨ug,ul⟩ := dilation (by norm_num : (0:ℝ)<1) hH u
    refine ⟨ug,?_⟩
    have L := (ThetaPrimitiveHyperbolaAsymptotic.normalized.comp ug).mul ul
    rw [mul_one] at L
    apply L.congr'
    filter_upwards [ug.eventually_gt_atTop 0] with i hi
    dsimp only [Function.comp_apply]
    field_simp [(scale_pos hi).ne']
  obtain ⟨ag,al⟩ := common a
  have bl := (common d).2
  have NZ := (slow.1.comp hH).eventually_gt_atTop 0
  have lo := al.sub V.2
  have up := bl.add V.2
  rw [sub_zero] at lo
  rw [add_zero] at up
  have bounds : ∀ᶠ i in l,(labels (L i)).card ≤ (above (p i) ((p i:ℝ)/H i)).card+2*(b*H i)*width (H i) ∧
      (above (p i) ((p i:ℝ)/H i)).card≤(labels (U i)).card+2*(b*H i)*width (H i) := by
    filter_upwards [pr,hH.eventually_gt_atTop 0,G,B.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
      NZ,ag.eventually_gt_atTop 0,r.eventually (gt_mem_nhds (show rho<1/2 by linarith)),
      V.1.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with i pi hi cg bh k li rat e
    let : Fact (p i).Prime := ⟨pi.1⟩
    have spp : (0:ℝ)<(p i).sqrt := Nat.cast_pos.mpr (Nat.sqrt_pos.mpr pi.1.pos)
    change (H i:ℝ)/(p i).sqrt<1/2 at rat
    rw [div_lt_iff₀ spp] at rat
    have sm : 2*H i≤(p i).sqrt := by exact_mod_cast (show (2:ℝ)*H i≤(p i).sqrt by linarith only [rat])
    have pp : (0:ℝ)<p i := Nat.cast_pos.mpr pi.1.pos
    change (b:ℝ)*((H i:ℝ)/p i)<1 at bh
    rw [←mul_div_assoc,div_lt_iff₀ pp,one_mul] at bh
    exact ThetaHardyBoundaryWindow.finite pi.2 hi bpos (by exact_mod_cast bh) sm k cg.le e li
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up
  · filter_upwards [bounds,hH.eventually_gt_atTop 0] with i t hi
    change ((labels (L i)).card:ℝ)/scale (H i)-2*b*H i*width (H i)/scale (H i)≤_
    rw [←sub_div]
    apply div_le_div_of_nonneg_right _ (scale_pos hi).le
    have h : ((labels (L i)).card:ℝ)≤(above (p i) ((p i:ℝ)/H i)).card+2*((b:ℝ)*H i)*width (H i) := by exact_mod_cast t.1
    linarith only [h]
  · filter_upwards [bounds,hH.eventually_gt_atTop 0] with i t hi
    change _≤((labels (U i)).card:ℝ)/scale (H i)+2*b*H i*width (H i)/scale (H i)
    rw [←add_div]
    apply div_le_div_of_nonneg_right _ (scale_pos hi).le
    have h : ((above (p i) ((p i:ℝ)/H i)).card:ℝ)≤(labels (U i)).card+2*((b:ℝ)*H i)*width (H i) := by exact_mod_cast t.2
    linarith only [h]

#print axioms original
end Arxiv.«2501.03234».ThetaHardyBoundaryCounts
