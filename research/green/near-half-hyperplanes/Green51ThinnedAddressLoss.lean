import Green51ThinnedAddressInputs

/-! # The explicit logarithmic density loss is smaller than the inverse square root -/

open scoped Pointwise

open Filter Real
open scoped Topology
namespace Green51ThinnedAddresses

noncomputable def loss (n : ℕ) : ℝ := (Nat.log 2 n+5:ℝ)/(4*n)

theorem loss_nonneg (n : ℕ) : 0≤loss n := by unfold loss; positivity

theorem loss_small : Tendsto (fun n : ℕ => sqrt n*loss n) atTop (𝓝 0) := by
  have log_inf : Tendsto (Nat.log 2) atTop atTop := by
    apply tendsto_atTop.2
    intro s
    filter_upwards [eventually_ge_atTop (2^s),eventually_ge_atTop 1] with n h hn
    exact (Nat.le_log_iff_pow_le (by decide) (by omega)).2 h
  have base : Tendsto (fun s : ℕ => (s:ℝ)/(sqrt 2)^s) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 (show 1<sqrt (2:ℝ) by nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤2),sqrt_nonneg (2:ℝ)])
  have frac : Tendsto (fun n : ℕ => (Nat.log 2 n:ℝ)/sqrt n) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall (fun _ => by positivity)) _ (base.comp log_inf)
    filter_upwards [eventually_ge_atTop 1] with n hn
    let s := Nat.log 2 n
    have p : ((sqrt 2)^s)^2=(2:ℝ)^s := by rw [pow_right_comm,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    have lo : (2:ℝ)^s≤n := by exact_mod_cast Nat.pow_log_le_self 2 (show n≠0 by omega)
    have h := sqrt_le_sqrt lo
    rw [←p,sqrt_sq (by positivity)] at h
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) h
  have root := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have small : Tendsto (fun n : ℕ => (5:ℝ)/sqrt n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop root
  have t := (frac.add small).div_const 4
  apply (show Tendsto _ _ (𝓝 (0:ℝ)) from by simpa using t).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have sp := sqrt_pos.mpr np
  dsimp [loss]
  field_simp [sp.ne',np.ne']
  nlinarith only [Real.sq_sqrt np.le,congrArg (fun t : ℝ => t*(Nat.log 2 n:ℝ)) (Real.sq_sqrt np.le)]

theorem log_dominates (s : ℕ) : s≤Nat.log 2 (dimension s) := by
  apply (Nat.le_log_iff_pow_le (by decide) (by unfold dimension; positivity)).2
  unfold dimension
  omega

end Green51ThinnedAddresses

#print axioms Green51ThinnedAddresses.loss
#print axioms Green51ThinnedAddresses.loss_nonneg
#print axioms Green51ThinnedAddresses.loss_small
#print axioms Green51ThinnedAddresses.log_dominates
