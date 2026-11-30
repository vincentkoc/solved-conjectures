import Green3ComponentDeficitScales

/-! # Endpoint and tail limits on the two test scales -/

namespace Green3ComponentTailLimits

open Real Filter Green3ComponentDeficitScales
open scoped Topology

noncomputable def edge (u : ℕ → ℝ) (n : ℕ) : ℝ := exp (-u n)

theorem edge_one {u : ℕ → ℝ} (h : Tendsto (fun n => u n/scale n) atTop (𝓝 (2/3))) :
    Tendsto (edge u) atTop (𝓝 1) := by
  change Tendsto (fun n => exp (-u n)) atTop (𝓝 1)
  simpa [Function.comp_def] using (continuous_exp.tendsto 0).comp (by
    simpa using (time_zero h).neg : Tendsto (fun n => -u n) atTop (𝓝 0))

theorem edge_unit {u : ℕ → ℝ} (h : Tendsto (fun n => u n/scale n) atTop (𝓝 (2/3))) :
    ∀ᶠ n in atTop, edge u n∈Set.Icc (0:ℝ) 1 := by
  filter_upwards [h.eventually_const_lt (show (0:ℝ)<2/3 by norm_num),positive_scale] with n hr ht
  have pos : 0<u n := (div_pos_iff.mp hr).elim (fun p => p.1) (fun p => False.elim ((not_lt_of_ge ht.le) p.2))
  exact ⟨(exp_pos _).le,by simpa [edge] using (exp_le_one_iff.mpr (neg_nonpos.mpr pos.le))⟩

theorem high_tail {n : ℕ} (hn : 1<n) : (edge highTime n)^(3*n)=1/(n:ℝ)^2 := by
  have nz : (n:ℝ)≠0 := by positivity
  rw [edge,←exp_nat_mul]
  have e : (↑(3*n):ℝ)*(-highTime n)= -(log n+log n) := by
    dsimp [highTime,scale]
    push_cast
    field_simp
    ring
  rw [e,exp_neg,exp_add,exp_log (by positivity)]
  ring

theorem low_tail {n : ℕ} (hn : 1<n) : (edge lowTime n)^(3*n)=(scale n)^2 := by
  have lp : 0<log n := log_pos (by exact_mod_cast hn)
  have nz : (n:ℝ)≠0 := by positivity
  rw [edge,←exp_nat_mul]
  let t := log (log n)-log n
  have e : (↑(3*n):ℝ)*(-lowTime n)=t+t := by
    dsimp [lowTime,t]
    push_cast
    field_simp
    ring
  rw [e,exp_add,show exp t=scale n by dsimp only [t,scale]; rw [exp_sub,exp_log lp,exp_log (by positivity)]]
  ring

theorem high_tail_ratio :
    Tendsto (fun n => (edge highTime n)^(3*n)/(scale n)^2) atTop (𝓝 0) := by
  have inv := tendsto_inv_atTop_zero.comp large_log
  apply (by simpa using inv.pow 2 : Tendsto (fun n : ℕ => (log n)⁻¹^2) atTop (𝓝 0)).congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  have pos : (0:ℝ)<n := by positivity
  rw [high_tail hn,scale]
  field_simp

theorem low_tail_ratio :
    Tendsto (fun n => (edge lowTime n)^(3*n)/(scale n)^2) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 1,positive_scale] with n hn hs
  rw [low_tail hn,div_self (by positivity)]

end Green3ComponentTailLimits

#print axioms Green3ComponentTailLimits.low_tail_ratio
