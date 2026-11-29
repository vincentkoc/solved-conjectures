import Green51RoundedColourLoads

/-! # Sampling parameters in the simultaneous colour and direction window -/

open scoped Pointwise

open Filter Real
open scoped Topology
namespace Green51BalancedOmissions

theorem critical_sample_sizes (N L : ℕ → ℕ) (grow : Tendsto N atTop atTop)
    (valid : ∀ᶠ n in atTop,1 ≤ L n ∧ L n ≤ N n) {t : ℝ}
    (center : Tendsto (fun n => (N n:ℝ)/(2*(L n:ℝ)^2)-log ((L n*(N n-1):ℕ):ℝ)) atTop (𝓝 t)) :
    let K := fun n => N n/L n
    let M := fun n => L n*(N n-1)
    Tendsto M atTop atTop ∧ (∀ᶠ n in atTop,1 ≤ K n) ∧
      Tendsto (fun n => (K n:ℝ)/N n) atTop (𝓝 0) ∧
      Tendsto (fun n => ((K n:ℝ)+1)^3/(N n:ℝ)^2) atTop (𝓝 0) ∧
      Tendsto (fun n => (M n:ℝ)*exp (-((K n:ℝ)^2/(2*N n)))) atTop (𝓝 (exp (-t))) := by
  intro K M
  let x := fun n => (N n:ℝ)/L n
  have gr := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp grow
  have gr' : Tendsto M atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [grow.eventually_ge_atTop (b+1),valid] with n hn hL
    exact (show b ≤ N n-1 by omega).trans (Nat.le_mul_of_pos_left _ hL.1)
  have nb := grow.eventually_ge_atTop 2
  have kpos : ∀ᶠ n in atTop,1 ≤ K n := valid.mono fun _ h => Nat.div_pos h.2 h.1
  have xpos : ∀ᶠ n in atTop,1 ≤ x n := by
    filter_upwards [kpos] with n h
    exact (show 1 ≤ (K n:ℝ) by exact_mod_cast h).trans Nat.cast_div_le
  have bound : ∀ᶠ n in atTop,x n^2 ≤ 6*(N n:ℝ)*log (N n) := by
    filter_upwards [nb,valid,center.eventually_lt_const (show t<t+1 by linarith),
      (Real.tendsto_log_atTop.comp gr).eventually_ge_atTop (t+1)] with n hn hL hc hl
    have pn : 0 < (N n:ℝ) := by exact_mod_cast (show 0<N n by omega)
    have pl : 0 < (L n:ℝ) := by exact_mod_cast hL.1
    have key := logarithmic_site_bound (N n) (L n) hn hL.1 hL.2
    have load : (N n:ℝ)/(2*(L n:ℝ)^2) ≤ 3*log (N n) := by
      dsimp only [Function.comp_apply] at hc hl
      linarith only [hc,hl,key]
    have eq' : x n^2/(2*N n)=(N n:ℝ)/(2*(L n:ℝ)^2) := by dsimp [x];field_simp <;> ring
    rw [←eq',div_le_iff₀ (by positivity)] at load
    linarith only [load]
  obtain ⟨small,tiny⟩ := logarithmic_samples (fun n => (N n:ℝ)) x gr xpos bound
  have ksmall : Tendsto (fun n => (K n:ℝ)/N n) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall (fun _ => by positivity)) _ small
    exact .of_forall fun n => div_le_div_of_nonneg_right Nat.cast_div_le (Nat.cast_nonneg _)
  have ktiny : Tendsto (fun n => ((K n:ℝ)+1)^3/(N n:ℝ)^2) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall (fun _ => by positivity)) _ tiny
    refine .of_forall fun n => ?_
    gcongr
    exact Nat.cast_div_le
  have gap : Tendsto (fun n => (N n:ℝ)/(2*(L n:ℝ)^2)-(K n:ℝ)^2/(2*N n)) atTop (𝓝 0) := by
    have est := nb.and valid |>.mono (fun n h => quota_load_rounding (N n) (L n) (by omega) h.2.1)
    exact squeeze_zero' (est.mono fun _ h => h.1) (est.mono fun _ h => h.2) small
  have rounded : Tendsto (fun n => (K n:ℝ)^2/(2*N n)-log (M n)) atTop (𝓝 t) := by
    have h := center.sub gap
    rw [sub_zero] at h
    apply h.congr
    intro n
    dsimp [M]
    ring
  have result := continuous_exp.continuousAt.tendsto.comp rounded.neg
  refine ⟨gr',kpos,ksmall,ktiny,result.congr' ?_⟩
  filter_upwards [gr'.eventually_gt_atTop 0] with n hn
  change exp (-((K n:ℝ)^2/(2*N n)-log (M n)))=_
  rw [neg_sub,sub_eq_add_neg,exp_add,exp_log (show 0<(M n:ℝ) by exact_mod_cast hn)]

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.critical_sample_sizes
