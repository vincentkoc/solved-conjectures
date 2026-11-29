import Green51GuaranteedPopularity

/-! # The all-dimension limit of the guaranteed hyperplane representation count -/

open scoped Pointwise

open Finset Filter Green50Downsets Green53ParityThreshold Module
open scoped Classical Topology
namespace Green51UnevenAddresses

theorem floor_limit : Tendsto (fun n : ℕ => (Nat.log 2 n:ℝ)/n) atTop (𝓝 0) := by
  have log_inf : Tendsto (Nat.log 2) atTop atTop := by
    apply tendsto_atTop.2
    intro s
    filter_upwards [eventually_ge_atTop (2^s),eventually_ge_atTop 1] with n h hn
    exact (Nat.le_log_iff_pow_le (by decide) (by omega)).2 h
  have base : Tendsto (fun s : ℕ => (s:ℝ)/2^s) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ)<2)
  apply squeeze_zero' (.of_forall (fun _ => by positivity)) _ (base.comp log_inf)
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by exact_mod_cast Nat.pow_log_le_self 2 (show n≠0 by omega))

theorem overhead_limit : Tendsto (fun n : ℕ => (2*(Nat.clog 2 n:ℝ)+1)/n) atTop (𝓝 0) := by
  have reciprocal : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have top : Tendsto (fun n : ℕ => 2*((Nat.log 2 n:ℝ)/n)+3*(1/(n:ℝ))) atTop (𝓝 0) := by
    simpa using (floor_limit.const_mul 2).add (reciprocal.const_mul 3)
  apply squeeze_zero' (.of_forall (fun _ => by positivity)) _ top
  filter_upwards [eventually_ge_atTop 1] with n hn
  have cl : Nat.clog 2 n≤Nat.log 2 n+1 := (Nat.clog_le_iff_le_pow (by decide)).2
    (Nat.lt_pow_succ_log_self (by decide : 1<2) n).le
  have real : (Nat.clog 2 n:ℝ)≤Nat.log 2 n+1 := by exact_mod_cast cl
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  field_simp [np.ne']
  linarith

theorem minimax_limit : Tendsto (fun n : ℕ => (n:ℝ)*value n 1/(2:ℝ)^n) atTop (𝓝 (1/2)) := by
  let e (n : ℕ) : ℝ := (2*(Nat.clog 2 n:ℝ)+1)/n
  have hi : Tendsto (fun n => 1/(2*(1-e n))) atTop (𝓝 (1/2:ℝ)) := by
    have ep : Tendsto e atTop (𝓝 0) := overhead_limit
    convert (tendsto_const_nhds (x:=(1:ℝ))).div ((tendsto_const_nhds.sub ep).const_mul 2) (by norm_num : 2*(1-(0:ℝ))≠0) using 1 <;> (first | rfl | norm_num <;> try (funext n; dsimp; ring))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
  · filter_upwards [eventually_ge_atTop 32] with n hn
    have h := lower_value hn
    have log : 1≤Nat.log 2 n := (Nat.le_log_iff_pow_le (by decide) (by omega)).2 (by norm_num;omega)
    have hnlo := Nat.mul_le_mul_right (value n 1) (Nat.mul_le_mul_left 2 (show n+1-Nat.log 2 n≤n by omega))
    have low : 2^n≤2*n*value n 1 := h.trans hnlo
    have real : (2:ℝ)^n≤2*n*value n 1 := by exact_mod_cast low
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  · filter_upwards [eventually_ge_atTop 32] with n hn
    have p := (parameters hn).1
    have s : 2*Nat.clog 2 n≤n := by omega
    have t : 1≤n-2*Nat.clog 2 n := by omega
    have h : 2*((n-2*Nat.clog 2 n-1:ℕ):ℝ)*(value n 1:ℝ)≤(2:ℝ)^n := by exact_mod_cast (by simpa using upper_value hn 1 : 2*(n-2*Nat.clog 2 n-1)*value n 1≤2^n)
    rw [Nat.cast_sub t,Nat.cast_sub s,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at h
    have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have gap : (2*(Nat.clog 2 n:ℕ)+1:ℕ)<n := by omega
    have gapR : 2*(Nat.clog 2 n:ℝ)+1<n := by exact_mod_cast gap
    have ep : e n<1 := (div_lt_one np).mpr gapR
    apply (le_div_iff₀ (mul_pos (by norm_num) (sub_pos.mpr ep))).mpr
    dsimp [e]
    field_simp [np.ne']
    nlinarith only [h,mul_le_mul_of_nonneg_left h np.le]

end Green51UnevenAddresses

#print axioms Green51UnevenAddresses.floor_limit
#print axioms Green51UnevenAddresses.overhead_limit
#print axioms Green51UnevenAddresses.minimax_limit
