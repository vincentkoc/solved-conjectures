import Green51ScaledHoleCounts

/-! # Explicit uncovered density below unit menu rate -/

open scoped Pointwise

open Real
namespace Green51NearTilingMenus

noncomputable def activity (ε : ℝ) := min (1/2) (ε/16)
noncomputable def hole_penalty (ε : ℝ) := (activity ε)^2
noncomputable def uncovered_share (ε : ℝ) := ε/(8*(1+|log (hole_penalty ε)|))

theorem activity_bounds {ε : ℝ} (ep : 0<ε) :
    0<activity ε ∧ activity ε≤1/2 ∧ activity ε≤ε/16 := by
  unfold activity
  exact ⟨lt_min (by norm_num) (by positivity),min_le_left _ _,min_le_right _ _⟩

theorem share_positive {ε : ℝ} (ep : 0<ε) : 0<uncovered_share ε := by unfold uncovered_share;positivity

theorem factor_positive {t y : ℝ} (tp : 0<t) (yp : 0<y) (δ : ℝ) : 0<near_factor t y δ := by
  unfold near_factor
  exact div_pos (by linarith only [yp,tp,add_one_le_exp t]) (mul_pos tp (rpow_pos_of_pos yp _))

theorem factor_cost {ε : ℝ} (ep : 0<ε) :
    log (near_factor (activity ε) (hole_penalty ε) (uncovered_share ε))≤ε/4 := by
  set t := activity ε
  set y := hole_penalty ε
  set δ := uncovered_share ε
  obtain ⟨tp,small,scale⟩ := activity_bounds ep
  change 0<t at tp
  change t≤1/2 at small
  change t≤ε/16 at scale
  have yp : 0<y := by change 0<t^2;positivity
  have dp : 0<δ := share_positive ep
  have z : 0<exp t-1+y := by linarith only [tp,yp,add_one_le_exp t]
  have sq := (abs_le.mp (abs_exp_sub_one_sub_id_le (x:=t) (by rw [abs_of_pos tp];linarith))).2
  have up : (exp t-1+y)/t≤1+2*t := by apply (div_le_iff₀ tp).mpr;change exp t-1+t^2≤_;nlinarith only [sq]
  have lh := log_le_sub_one_of_pos (div_pos z tp)
  rw [log_div z.ne' tp.ne'] at lh
  have logloss : δ*|log y|≤ε/8 := by
    have den : 0<8*(1+|log y|) := by positivity
    have id : δ*(8*(1+|log y|))=ε := by change (ε/(8*(1+|log y|)))*(8*(1+|log y|))=ε;field_simp
    nlinarith only [id,dp]
  unfold near_factor
  rw [log_div z.ne' (mul_pos tp (rpow_pos_of_pos yp _)).ne',log_mul tp.ne' (rpow_pos_of_pos yp _).ne',log_rpow yp]
  linarith only [lh,up,scale,logloss,mul_le_mul_of_nonneg_left (neg_le_abs (log y)) dp.le]

end Green51NearTilingMenus

#print axioms Green51NearTilingMenus.activity
#print axioms Green51NearTilingMenus.hole_penalty
#print axioms Green51NearTilingMenus.uncovered_share
#print axioms Green51NearTilingMenus.activity_bounds
#print axioms Green51NearTilingMenus.share_positive
#print axioms Green51NearTilingMenus.factor_positive
#print axioms Green51NearTilingMenus.factor_cost
