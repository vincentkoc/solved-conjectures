import ThetaHardyResonantProjection

/-! Critical schedules exist for every product layer and boundary parameter, and force spacing asymptotic to log(k)/log M. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyCriticalSpacing
open ThetaHardyResonantWeights ThetaHardyDegreeSpacing ThetaHardyLatticeEnvelope

lemma log_mass {k M : ℕ} (hk : 0<k) (hm : 0<M) (d : ℝ) :
    log (mass k d M)=log k-d*log M := by
  have mp : 0<(M:ℝ) := Nat.cast_pos.mpr hm
  rw [mass,multiplier_form hm,log_mul (Nat.cast_pos.mpr hk).ne' (rpow_pos_of_pos mp _).ne',log_rpow mp]
  ring

theorem spacing_limit {M : ℕ} (hm : 1<M) {d : ℕ → ℝ} {v : ℝ} (hv : 0<v)
    (L : Tendsto (fun k => mass k (d k) M) atTop (𝓝 v)) :
    Tendsto (fun k => spacing k (d k)) atTop (𝓝 (1/log M)) := by
  have mlog := log_pos (show (1:ℝ)<M by exact_mod_cast hm)
  have grow : Tendsto (fun k : ℕ => log ((k:ℝ)+1)) atTop atTop :=
    tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add (tendsto_const_nhds (x:=1)))
  have LL := (continuousAt_log hv.ne').tendsto.comp L
  have T := (tendsto_log_nat_add_one_sub_log.add LL).div_atTop grow
  have A := (T.const_sub 1).div_const (log M)
  rw [sub_zero] at A
  apply A.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  change (1-((log ((k:ℝ)+1)-log k)+log (mass k (d k) M))/log ((k:ℝ)+1))/log M=_
  rw [log_mass hk (by omega),spacing]
  have kl := log_pos (show (1:ℝ)<k+1 by linarith only [(Nat.cast_pos.mpr hk : (0:ℝ)<k)])
  field_simp [mlog.ne',kl.ne']
  ring

theorem grows {M : ℕ} (hm : 1<M) {d : ℕ → ℝ} {v : ℝ} (hv : 0<v)
    (L : Tendsto (fun k => mass k (d k) M) atTop (𝓝 v)) : Tendsto d atTop atTop := by
  have ml := log_pos (show (1:ℝ)<M by exact_mod_cast hm)
  have H := (spacing_limit hm hv L).pos_mul_atTop (one_div_pos.mpr ml) (tendsto_log_atTop.comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add (tendsto_const_nhds (x:=1))))
  apply H.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact div_mul_cancel₀ _ (log_pos (show (1:ℝ)<k+1 by linarith only [(Nat.cast_pos.mpr hk : (0:ℝ)<k)])).ne'

def schedule (M : ℕ) (v : ℝ) (k : ℕ) := log (1+((k:ℝ)+1)/v)/log M

theorem realizes {M : ℕ} (hm : 1<M) {v : ℝ} (hv : 0<v) :
    (∀ k,0<schedule M v k) ∧ Tendsto (fun k => mass k (schedule M v k) M) atTop (𝓝 v) := by
  have mp : (1:ℝ)<M := by exact_mod_cast hm
  have ml := log_pos mp
  have p (k : ℕ) : 1<1+((k:ℝ)+1)/v := by have := div_pos (by positivity : 0<(k:ℝ)+1) hv;linarith
  refine ⟨fun k => div_pos (log_pos (p k)) ml,?_⟩
  have grow : Tendsto (fun k : ℕ => ((k:ℝ)+1)+v) atTop atTop :=
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add (tendsto_const_nhds (x:=1))).atTop_add tendsto_const_nhds
  have T := ((grow.const_div_atTop (1+v)).const_sub 1).const_mul v
  rw [sub_zero,mul_one] at T
  apply T.congr'
  filter_upwards with k
  rw [mass,multiplier_form (by omega),rpow_neg (Nat.cast_nonneg M),rpow_def_of_pos (zero_lt_one.trans mp),schedule,
    show log M*(log (1+((k:ℝ)+1)/v)/log M)=log (1+((k:ℝ)+1)/v) by field_simp,exp_log (zero_lt_one.trans (p k))]
  field_simp <;> ring

#print axioms spacing_limit
#print axioms grows
#print axioms realizes
end Arxiv.«2501.03234».ThetaHardyCriticalSpacing
