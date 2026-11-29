import ThetaLCMPredictionLimit

/-! Changing from a cutoff on conductors to an integer budget on the period. -/
namespace Arxiv.«2501.03234».ThetaPeriodBudgetCalibration
open Filter Topology Real ThetaLCMPredictionLimit
noncomputable section

def index (a : ℝ) (B : ℕ) := ⌊a*log B⌋₊
def price (B : ℕ) := log B*log (log B)

theorem log_top : Tendsto (fun B : ℕ => log B) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem index_top {a : ℝ} (ha : 0 < a) : Tendsto (index a) atTop atTop :=
  tendsto_nat_floor_atTop.comp (log_top.const_mul_atTop ha)

theorem index_ratio {a : ℝ} (ha : 0 < a) :
    Tendsto (fun B : ℕ => (index a B:ℝ)/log B) atTop (𝓝 a) :=
  (tendsto_nat_floor_mul_div_atTop ha.le).comp log_top

theorem scale_ratio {a : ℝ} (ha : 0 < a) :
    Tendsto (fun B => scale (index a B)/price B) atTop (𝓝 a) := by
  have L := ((index_ratio ha).log ha.ne').div_atTop (tendsto_log_atTop.comp log_top)
  have T := (index_ratio ha).mul ((tendsto_const_nhds (x:=(1:ℝ))).add L)
  rw [add_zero,mul_one] at T
  apply T.congr'
  filter_upwards [(index_top ha).eventually (eventually_gt_atTop (1:ℕ)),
    log_top.eventually (eventually_gt_atTop (1:ℝ))] with B hn hl
  have n := Nat.cast_pos (α:=ℝ).mpr (show 0 < index a B by omega)
  have h := log_pos hl
  change ((index a B:ℝ)/log B)*(1+log ((index a B:ℝ)/log B)/log (log B))=_
  rw [log_div n.ne' (by linarith)]
  unfold scale price
  field_simp;ring

theorem budget_limit {a : ℝ} (ha : 0 < a) {F : ℕ → ℝ} {D : ℝ}
    (H : Tendsto (fun Y => scale Y*F Y) atTop (𝓝 D)) :
    Tendsto (fun B => price B*F (index a B)) atTop (𝓝 (D/a)) := by
  have T := (H.comp (index_top ha)).div (scale_ratio ha) ha.ne'
  apply T.congr'
  filter_upwards [(index_top ha).eventually (eventually_gt_atTop (1:ℕ)),
    log_top.eventually (eventually_gt_atTop (1:ℝ))] with B hn hl
  change (scale (index a B)*F (index a B))/(scale (index a B)/price B)=_
  have s := scale_pos hn
  have p : 0 < price B := mul_pos (by linarith) (log_pos hl)
  field_simp

theorem cost_limit {a : ℝ} (ha : 0 < a) {f : ℕ → ℝ}
    (H : Tendsto (fun Y : ℕ => f Y/Y) atTop (𝓝 1)) :
    Tendsto (fun B => f (index a B)/log B) atTop (𝓝 a) := by
  have T := (H.comp (index_top ha)).mul (index_ratio ha)
  rw [one_mul] at T
  apply T.congr'
  filter_upwards [(index_top ha).eventually (eventually_gt_atTop (0:ℕ))] with B hb
  change (f (index a B)/(index a B:ℝ))*((index a B:ℝ)/log B)=_
  rw [div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr hb.ne')]

#print axioms scale_ratio
#print axioms budget_limit
#print axioms cost_limit
end
end Arxiv.«2501.03234».ThetaPeriodBudgetCalibration
