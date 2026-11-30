import Green51BernoulliEventPenalty
import Green51EmptyBinMenuUpper

/-! # The quadratic information penalty for a histogram event -/

open scoped Pointwise

open Finset Real Green51EmptyBinFrontier Green51NearTilingMenus
namespace Green51NearCoverRigidity

noncomputable def adjustment (s u : ℝ) := 1+(exp (-s)-1)*u
noncomputable def event_factor (t s u v : ℝ) := exp t*adjustment s u/((penalty t)^(share t)*exp (-s*v))

theorem adjustment_positive (s u : ℝ) (un : 0≤u) (uu : u≤1) : 0<adjustment s u := by
  by_cases z : u=0
  · simp [adjustment,z]
  have h := mul_pos (exp_pos (-s)) (lt_of_le_of_ne un (Ne.symm z))
  unfold adjustment
  linarith

theorem exact_factor {t : ℝ} (tp : 0<t) (tu : t≤1) :
    exp (1-cost t)=exp t/(penalty t)^(share t) := by
  have y := (penalty_range tp tu).1
  have f := factor_positive tp y (share t)
  rw [←exact_cost tp tu,sub_sub_cancel,exp_log f]
  unfold near_factor
  rw [show exp t-1+penalty t=t*exp t by unfold penalty;ring]
  field_simp

theorem rate_gain {t u η : ℝ} (tp : 0<t) (tu : t≤1) (un : 0≤u) (uu : u≤1) (ep : 0<η) :
    event_factor t (4*η) u (u-η)≤exp (1-cost t-2*η^2) := by
  set s := 4*η
  have hoe := bernoulli_penalty un uu (show 0< s by dsimp [s];positivity)
  have eq : event_factor t s u (u-η)=exp (1-cost t)*(adjustment s u*exp (s*u))*exp (-s*η) := by
    rw [exact_factor tp tu,event_factor,show -s*(u-η)= -(s*u)+s*η by ring,exp_add,exp_neg,
      show -s*η= -(s*η) by ring,exp_neg]
    field_simp
  rw [eq]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hoe (exp_pos _).le) (exp_pos _).le).trans_eq
  rw [←exp_add,←exp_add]
  congr 1
  dsimp [s]
  ring

end Green51NearCoverRigidity

#print axioms Green51NearCoverRigidity.adjustment
#print axioms Green51NearCoverRigidity.event_factor
#print axioms Green51NearCoverRigidity.adjustment_positive
#print axioms Green51NearCoverRigidity.exact_factor
#print axioms Green51NearCoverRigidity.rate_gain
