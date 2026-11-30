import ThetaHardyPowerHeightIndex
import ThetaHardyPowerHeightSchedules

/-! The floor of p/y in the intermediate range tracks the reciprocal height in logarithmic coordinates. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyUniformMiddleScale
open ThetaHardyPowerHeightIndex (index)
variable {l : Filter ℕ} {y : ℕ → ℝ}

theorem bounds (P : Tendsto id l atTop) (V : Tendsto (fun p : ℕ => (p:ℝ)/y p) l atTop)
    (Y : Tendsto (fun p : ℕ => y p/√(p:ℝ)) l atTop) :
    let H p := index p (y p)
    Tendsto H l atTop ∧ Tendsto (fun p : ℕ => (H p:ℝ)/p.sqrt) l (𝓝 0) ∧
    (∀ᶠ p : ℕ in l,(H p:ℝ)≤1*√(p:ℝ)) ∧
    (∀ᶠ p : ℕ in l,(p:ℝ)/(H p+1:ℕ)≤y p ∧ y p≤(p:ℝ)/H p) ∧
    Tendsto (fun p : ℕ => (log (H p:ℝ)-log ((p:ℝ)/y p))/log p) l (𝓝 0) := by
  intro H
  have G : Tendsto H l atTop := tendsto_nat_floor_atTop.comp V
  have pp := P.eventually_gt_atTop 1
  have T := tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp P)
  have rad : Tendsto (fun n : ℕ => (n.sqrt:ℝ)/√(n:ℝ)) l (𝓝 1) := by
    simpa only [Function.comp_def,id_eq,nat_floor_real_sqrt_eq_nat_sqrt] using (tendsto_nat_floor_div_atTop (R:=ℝ)).comp T
  have trunc : ∀ᶠ p : ℕ in l,0<y p ∧ (H p:ℝ)≤(p:ℝ)/y p ∧ (p:ℝ)/y p<(H p:ℝ)+1 := by
    filter_upwards [pp,Y.eventually_gt_atTop 0] with p pr gr
    have rt := sqrt_pos.mpr (show (0:ℝ)<p by exact_mod_cast (Nat.zero_lt_of_lt pr))
    have pos : 0<y p := (div_pos_iff_of_pos_right rt).mp gr
    exact ⟨pos,Nat.floor_le (div_nonneg (Nat.cast_nonneg p) pos.le),Nat.lt_floor_add_one _⟩
  have limit : Tendsto (fun p : ℕ => (H p:ℝ)/√(p:ℝ)) l (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => div_nonneg (Nat.cast_nonneg _) (sqrt_nonneg _)) _ Y.inv_tendsto_atTop
    filter_upwards [pp,trunc] with p pr t
    have rt := sqrt_pos.mpr (show (0:ℝ)<p by exact_mod_cast (Nat.zero_lt_of_lt pr))
    change (H p:ℝ)/√(p:ℝ)≤(y p/√(p:ℝ))⁻¹
    apply (div_le_div_of_nonneg_right t.2.1 rt.le).trans_eq
    field_simp [t.1.ne',rt.ne']
    nlinarith only [sq_sqrt (Nat.cast_nonneg p)]
  have ratio := limit.div rad one_ne_zero
  rw [zero_div] at ratio
  refine ⟨G,?_,?_,?_,?_⟩
  · apply ratio.congr'
    filter_upwards [pp] with p pr
    exact div_div_div_cancel_right₀ (sqrt_pos.mpr (show (0:ℝ)<p by exact_mod_cast Nat.zero_lt_of_lt pr)).ne' _ _
  · filter_upwards [limit.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),pp] with p q h
    exact ((div_lt_iff₀ (sqrt_pos.mpr (show (0:ℝ)<p by exact_mod_cast Nat.zero_lt_of_lt h))).mp q).le
  · filter_upwards [trunc,G.eventually_gt_atTop 0] with p t h
    refine ⟨(div_le_iff₀ (by positivity)).mpr ?_,(le_div_iff₀ (Nat.cast_pos.mpr h)).mpr ?_⟩
    · push_cast
      nlinarith only [(div_lt_iff₀ t.1).mp t.2.2]
    · simpa [mul_comm] using (le_div_iff₀ t.1).mp t.2.1
  · have F := ((tendsto_nat_floor_div_atTop (R:=ℝ)).comp V).log one_ne_zero
    rw [log_one] at F
    have Z := F.div_atTop (tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp P))
    apply Z.congr'
    filter_upwards [trunc,G.eventually_gt_atTop 0,pp] with p t h pi
    change log ((H p:ℝ)/((p:ℝ)/y p))/log (p:ℝ)=_
    change 1<p at pi
    rw [log_div (Nat.cast_ne_zero.mpr h.ne') (div_pos (Nat.cast_pos.mpr (Nat.zero_lt_of_lt pi)) t.1).ne']

end Arxiv.«2501.03234».ThetaHardyUniformMiddleScale
#print axioms Arxiv.«2501.03234».ThetaHardyUniformMiddleScale.bounds
