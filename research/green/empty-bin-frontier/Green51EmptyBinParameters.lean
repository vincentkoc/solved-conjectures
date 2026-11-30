import Green51NearCoverParameters

/-! # Exponential weights for a prescribed uncovered fraction -/

open scoped Pointwise

open Real Green51NearTilingMenus
namespace Green51EmptyBinFrontier

noncomputable def share (t : ℝ) := (t-1+exp (-t))/t
noncomputable def penalty (t : ℝ) := 1+(t-1)*exp t
noncomputable def cost (t : ℝ) := 1-t+share t*log (penalty t)

theorem share_eq {t : ℝ} (tp : 0<t) : share t=1-(1-exp (-t))/t := by
  unfold share;field_simp;ring

theorem penalty_eq {t : ℝ} (tp : 0<t) : penalty t=t*exp t*share t := by
  unfold penalty share
  rw [exp_neg]
  field_simp
  ring

theorem share_pos {t : ℝ} (tp : 0<t) : 0< share t := by
  apply div_pos _ tp
  have h := Real.add_one_lt_exp (neg_ne_zero.mpr tp.ne')
  linarith

theorem penalty_range {t : ℝ} (tp : 0<t) (tu : t≤1) : 0<penalty t ∧ penalty t≤1 := by
  constructor
  · rw [penalty_eq tp];exact mul_pos (mul_pos tp (exp_pos t)) (share_pos tp)
  · unfold penalty
    linarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr tu) (exp_pos t).le]

theorem share_one : share 1=exp (-1) := by simp [share]

theorem exact_cost {t : ℝ} (tp : 0<t) (tu : t≤1) : 1-log (near_factor t (penalty t) (share t))=cost t := by
  have yp := (penalty_range tp tu).1
  have eq : exp t-1+penalty t=t*exp t := by unfold penalty;ring
  rw [near_factor,eq,show t*exp t/(t*penalty t^share t)=exp t/penalty t^share t by field_simp,
    log_div (exp_pos _).ne' (rpow_pos_of_pos yp _).ne',log_exp,log_rpow yp]
  unfold cost;ring

end Green51EmptyBinFrontier

#print axioms Green51EmptyBinFrontier.share
#print axioms Green51EmptyBinFrontier.penalty
#print axioms Green51EmptyBinFrontier.cost
#print axioms Green51EmptyBinFrontier.share_eq
#print axioms Green51EmptyBinFrontier.penalty_eq
#print axioms Green51EmptyBinFrontier.share_pos
#print axioms Green51EmptyBinFrontier.penalty_range
#print axioms Green51EmptyBinFrontier.share_one
#print axioms Green51EmptyBinFrontier.exact_cost
