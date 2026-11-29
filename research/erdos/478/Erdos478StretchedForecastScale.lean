import Erdos478OracleListBounds

/-! # Logarithmic scale for stretched-exponential forecast lists -/

namespace Erdos478.CollisionPatterns
open Filter Topology Real
noncomputable section

def stretchScale (η : ℝ) (J : ℕ) : ℝ := (log J)^η
def stretchCap (η : ℝ) (J : ℕ) : ℕ := ⌈exp (stretchScale η J)⌉₊
def stretchCut (η : ℝ) (J : ℕ) : ℕ := (stretchCap η J)^2

theorem stretch_scale_growth {η : ℝ} (hp : 0<η) : Tendsto (stretchScale η) atTop atTop :=
  (tendsto_rpow_atTop hp).comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem stretch_cut_growth {η : ℝ} (hp : 0<η) : Tendsto (stretchCut η) atTop atTop := by
  have cap : Tendsto (stretchCap η) atTop atTop := tendsto_nat_ceil_atTop.comp
    (tendsto_exp_atTop.comp (stretch_scale_growth hp))
  exact tendsto_atTop_mono (fun J => Nat.le_self_pow (by decide : 2≠0) _) cap

theorem log_stretch_cut {η : ℝ} (hp : 0<η) :
    Tendsto (fun J => log (stretchCut η J)/stretchScale η J) atTop (𝓝 2) := by
  have big := stretch_scale_growth hp
  have grow := tendsto_exp_atTop.comp big
  have ratio : Tendsto (fun J => (stretchCap η J:ℝ)/exp (stretchScale η J)) atTop (𝓝 1) :=
    tendsto_nat_ceil_div_atTop.comp grow
  have h := (continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp ratio
  rw [log_one] at h
  have L := ((h.div_atTop big).add_const 1).const_mul 2
  rw [zero_add,mul_one] at L
  apply L.congr'
  filter_upwards [big.eventually_gt_atTop 0] with J hj
  have c : 0<stretchCap η J := Nat.ceil_pos.mpr (exp_pos _)
  have pos : (0:ℝ)<stretchCap η J := by exact_mod_cast c
  change 2*(log ((stretchCap η J:ℝ)/exp (stretchScale η J))/stretchScale η J+1)=
    log (((stretchCap η J)^2:ℕ):ℝ)/stretchScale η J
  rw [log_div pos.ne' (exp_pos _).ne',log_exp,Nat.cast_pow,log_pow]
  field_simp [hj.ne']
  ring

theorem loglog_stretch_cut {η : ℝ} (hp : 0<η) :
    Tendsto (fun J => log (log (stretchCut η J))/log (log J)) atTop (𝓝 η) := by
  have h := (continuousAt_log (by norm_num : (2:ℝ)≠0)).tendsto.comp (log_stretch_cut hp)
  have L := (h.div_atTop loglog_grows).add_const η
  rw [zero_add] at L
  apply L.congr'
  filter_upwards [(stretch_cut_growth hp).eventually_ge_atTop 2,loglog_grows.eventually_gt_atTop 0,
    eventually_ge_atTop 2] with J hc hlog hj
  have j := log_pos (by exact_mod_cast (show 1<J by omega) : 1<(J:ℝ))
  have c := log_pos (by exact_mod_cast (show 1<stretchCut η J by omega) : 1<(stretchCut η J:ℝ))
  change log (log (stretchCut η J)/(log J)^η)/log (log J)+η=_
  rw [log_div c.ne' (rpow_pos_of_pos j _).ne',log_rpow j]
  field_simp [hlog.ne']
  ring

theorem stretch_cut_order {η : ℝ} (hp : 0<η) (h1 : η<1) :
    ∀ᶠ J : ℕ in atTop, stretchCut η J≤J := by
  filter_upwards [(loglog_stretch_cut hp).eventually_lt_const h1,loglog_grows.eventually_gt_atTop 0,
    eventually_ge_atTop 2] with J h p hj
  have lt := (div_lt_one p).mp h
  by_contra! large
  have jp : 1<(J:ℝ) := by exact_mod_cast (show 1<J by omega)
  exact lt.not_ge (log_le_log (log_pos jp) (log_le_log (zero_lt_one.trans jp) (by exact_mod_cast large.le)))

#print axioms stretch_cut_growth
#print axioms log_stretch_cut
#print axioms loglog_stretch_cut
#print axioms stretch_cut_order
end
end Erdos478.CollisionPatterns
