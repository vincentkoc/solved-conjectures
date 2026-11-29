import ThetaHardyPowerHeightFloor
import ThetaHardyPowerHeightAxis
import ThetaHardySignedTailMoving

/-! Power-scale envelopes determine the signed unit-axis mass and the logarithmic normalization. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyPowerHeightSchedules
open ThetaHardyPowerHeightFloor ThetaHardySignedTailMesh

theorem scales {ι : Type*} {l : Filter ι} {p H : ι → ℕ} (P : Tendsto p l atTop)
    {a b β : ℝ} (ha : 0<a) (hb : 0<b) (pos : 0<β) (half : β<1/2)
    (lo : ∀ᶠ i in l,a*(p i:ℝ)^β≤H i) (hi : ∀ᶠ i in l,(H i:ℝ)≤b*(p i:ℝ)^β) :
    Tendsto H l atTop ∧ Tendsto (fun i => (H i:ℝ)/(p i).sqrt) l (𝓝 0) ∧
    Tendsto (fun i => log (H i:ℝ)/log (p i:ℝ)) l (𝓝 β) := by
  let x i := (p i:ℝ)
  have X : Tendsto x l atTop := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp P
  obtain ⟨G,_,A⟩ := ThetaHardyPowerHeightFloor.scales X ha pos
  have B := (ThetaHardyPowerHeightFloor.scales X hb pos).2.2
  have bounds : ∀ᶠ i in l,cut (x i) a β≤H i ∧ H i≤cut (x i) b β := by
    filter_upwards [lo,hi] with i left right
    exact ⟨Nat.floor_le_of_le left,Nat.le_floor right⟩
  have HG : Tendsto H l atTop := tendsto_atTop_mono' l (bounds.mono fun _ b => b.1) G
  have rad := tendsto_sqrt_atTop.comp X
  have R : Tendsto (fun i => ((p i).sqrt:ℝ)/√(x i)) l (𝓝 1) := by
    simpa only [Function.comp_def,x,nat_floor_real_sqrt_eq_nat_sqrt] using (tendsto_nat_floor_div_atTop (R:=ℝ)).comp rad
  have up := (below_root X hb pos half).div R one_ne_zero
  rw [zero_div] at up
  refine ⟨HG,?_,?_⟩
  · apply squeeze_zero' (Eventually.of_forall fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _ up
    filter_upwards [bounds,P.eventually_gt_atTop 0] with i h pi
    change (H i:ℝ)/(p i).sqrt≤((cut (x i) b β:ℝ)/√(x i))/((p i).sqrt/√(x i))
    rw [div_div_div_cancel_right₀ (sqrt_pos.mpr (Nat.cast_pos.mpr pi)).ne']
    exact div_le_div_of_nonneg_right (by exact_mod_cast h.2) (Nat.cast_nonneg _)
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' A B
    · filter_upwards [bounds,G.eventually_gt_atTop 0,P.eventually_gt_atTop 1] with i h m pi
      exact div_le_div_of_nonneg_right (log_le_log (Nat.cast_pos.mpr m) (by exact_mod_cast h.1))
        (log_pos (show (1:ℝ)<p i by exact_mod_cast pi)).le
    · filter_upwards [bounds,HG.eventually_gt_atTop 0,P.eventually_gt_atTop 1] with i h m pi
      exact div_le_div_of_nonneg_right (log_le_log (Nat.cast_pos.mpr m) (by exact_mod_cast h.2))
        (log_pos (show (1:ℝ)<p i by exact_mod_cast pi)).le

theorem axis {ι : Type*} {l : Filter ι} {p H : ι → ℕ} (P : Tendsto p l atTop) (G : Tendsto H l atTop)
    {β : ℝ} (L : Tendsto (fun i => log (H i:ℝ)/log (p i:ℝ)) l (𝓝 β)) :
    Tendsto (fun i => axisWeight (H i)/log (p i:ℝ)) l (𝓝 (β/2)) := by
  have r := (ThetaHardyPowerHeightAxis.centered.comp G).div_atTop
    (tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp P))
  have v := r.add (L.div_const 2)
  rw [zero_add] at v
  apply v.congr
  intro i
  change (axisWeight (H i)-log (H i:ℝ)/2)/log (p i:ℝ)+(log (H i:ℝ)/log (p i:ℝ))/2=_
  ring

end Arxiv.«2501.03234».ThetaHardyPowerHeightSchedules
#print axioms Arxiv.«2501.03234».ThetaHardyPowerHeightSchedules.scales
#print axioms Arxiv.«2501.03234».ThetaHardyPowerHeightSchedules.axis
