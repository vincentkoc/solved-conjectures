import Green51EmptyBinParameters
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Parameterizing every subtypical uncovered fraction -/

open scoped Pointwise

open Set Real Filter
namespace Green51EmptyBinFrontier
open scoped Topology

theorem share_derivative {t : ℝ} (tp : 0<t) :
    HasDerivAt share ((1-(1+t)*exp (-t))/t^2) t := by
  have h : HasDerivAt (fun x : ℝ => x-1+exp (-x)) (1-exp (-t)) t := by
    simpa only [id_eq,mul_neg,neg_mul,mul_one,one_mul,sub_eq_add_neg] using ((hasDerivAt_id' t).sub_const 1).fun_add ((hasDerivAt_id' t).fun_neg.exp)
  rw [show (1-(1+t)*exp (-t))/t^2=((1-exp (-t))*t-(t-1+exp (-t))*1)/t^2 by ring]
  exact h.fun_div (hasDerivAt_id' t) tp.ne'

theorem derivative_pos {t : ℝ} (tp : 0<t) : 0<deriv share t := by
  rw [(share_derivative tp).deriv]
  apply div_pos _ (sq_pos_of_pos tp)
  have h := mul_lt_mul_of_pos_right (add_one_lt_exp tp.ne') (exp_pos (-t))
  rw [←exp_add,add_neg_cancel,exp_zero] at h
  linarith

theorem continuous_share : Continuous share := by
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases z : t=0
  · subst t
    apply Metric.continuousAt_iff.mpr
    intro ε ep
    refine ⟨min 1 ε,lt_min zero_lt_one ep,?_⟩
    intro x hx
    rw [Real.dist_eq,sub_zero] at hx
    rw [Real.dist_eq,show share 0=0 by simp [share],sub_zero]
    by_cases nz : x=0
    · simpa [nz,share] using ep
    have h := Real.abs_exp_sub_one_sub_id_le (x:=-x) (by rw [abs_neg];exact (lt_min_iff.mp hx).1.le)
    rw [neg_sq,show exp (-x)-1- -x=x-1+exp (-x) by ring] at h
    have xa : 0 < |x| := abs_pos.mpr nz
    rw [share,abs_div]
    exact ((div_le_iff₀ xa).mpr (by simpa [←sq_abs x,pow_two] using h)).trans_lt (lt_min_iff.mp hx).2
  · unfold share
    fun_prop (disch := assumption)

theorem share_increasing : StrictMonoOn share (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) continuous_share.continuousOn
  intro t ht;rw [interior_Icc] at ht
  exact derivative_pos ht.1

theorem parameter {δ : ℝ} (dp : 0<δ) (du : δ<exp (-1)) :
    ∃! t : ℝ,t∈Ioo 0 1 ∧ share t=δ := by
  have inner : δ∈Ioo (share 0) (share 1) := by simpa [share_one,share] using And.intro dp du
  obtain ⟨t,ht,h⟩ := intermediate_value_Ioo (show (0:ℝ)≤1 by norm_num) continuous_share.continuousOn inner
  refine ⟨t,⟨ht,h⟩,?_⟩
  intro u hu
  exact share_increasing.injOn (Ioo_subset_Icc_self hu.1) (Ioo_subset_Icc_self ht) (hu.2.trans h.symm)

end Green51EmptyBinFrontier

#print axioms Green51EmptyBinFrontier.share_derivative
#print axioms Green51EmptyBinFrontier.derivative_pos
#print axioms Green51EmptyBinFrontier.continuous_share
#print axioms Green51EmptyBinFrontier.share_increasing
#print axioms Green51EmptyBinFrontier.parameter
