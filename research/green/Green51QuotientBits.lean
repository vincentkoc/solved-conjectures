import Mathlib

/-! # Bit counts for doubles of sparse binary families -/
namespace Green51QuotientExamples

theorem pair_bits (m : ℕ) (hm : 2 ≤ m) :
    2^(2*m-2) ≤ (2^m).choose 2+1 ∧ (2^m).choose 2+1 < 2^(2*m-1) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m≠0 by omega)
  let t := 2^a
  have big : 2 ≤ t := by
    exact (show 2^1 ≤ 2^a from Nat.pow_le_pow_right (by decide) (by omega))
  have lo : 2^(2*(a+1)-2) = t*t := by
    rw [show 2*(a+1)-2=a+a by omega,pow_add]
  have hi : 2^(2*(a+1)-1) = t*t*2 := by
    rw [show 2*(a+1)-1=(a+a)+1 by omega,pow_succ,pow_add]
  have cnt : (2^(a+1)).choose 2 = t*(2*t-1) := by
    rw [Nat.choose_two_right, pow_succ]
    change t*2*(t*2-1)/2 = _
    rw [Nat.mul_comm t 2,Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0<2)]
  rw [lo,hi,cnt]
  have decomp : 2*t-1+1=2*t := by omega
  have h := congrArg (fun c : ℕ => t*c) decomp
  constructor <;> nlinarith only [h,big, Nat.mul_le_mul_left t (show 1≤t by omega)]

def quotientBits (n : ℕ) : ℕ := 2*((n+2)/4)-2-(Nat.log 2 n+1)

theorem bits_fit (n : ℕ) : quotientBits n ≤ n := by unfold quotientBits; omega

theorem bits_budget (n : ℕ) : quotientBits n * 2^(quotientBits n) ≤ 2^(2*((n+2)/4)-2) := by
  let b := 2*((n+2)/4)-2
  let t := Nat.log 2 n+1
  have level : quotientBits n = b-t := rfl
  by_cases fits : t≤b
  · have le : quotientBits n ≤ 2^t := (bits_fit n).trans (Nat.lt_pow_succ_log_self (by decide : 1<2) n).le
    calc
      _ ≤ 2^t*2^(quotientBits n) := Nat.mul_le_mul_right _ le
      _ = _ := by rw [←pow_add]; congr 1; change t+(b-t)=b; omega
  · simp [level, Nat.sub_eq_zero_of_le (by omega : b ≤ t)]


open Filter Topology in
/-- The explicit surjective images recover one half of all ambient bits asymptotically. -/
theorem bits_ratio : Tendsto (fun n : ℕ => (quotientBits n:ℝ)/n) atTop (𝓝 (1/2:ℝ)) := by
  have logzero : Tendsto (fun n : ℕ => Real.logb 2 n / (n:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,id_eq] using
      ((Real.isLittleO_logb_id_atTop (b:=2)).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop)
  have vanish : Tendsto (fun n : ℕ => (4:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have lo : ∀ᶠ n : ℕ in atTop, (1/2:ℝ)-Real.logb 2 n/n-4/n ≤ (quotientBits n:ℝ)/n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have pos : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have a : n ≤ 2*quotientBits n + 2*(Nat.log 2 n)+8 := by unfold quotientBits;omega
    have a' : (n:ℝ) ≤ 2*(quotientBits n:ℝ)+2*(Nat.log 2 n:ℝ)+8 := by exact_mod_cast a
    have b : (Nat.log 2 n:ℝ) ≤ Real.logb 2 n := by
      rw [←Real.natFloor_logb_natCast]
      exact Nat.floor_le (Real.logb_nonneg (by norm_num) (by exact_mod_cast hn))
    rw [le_div_iff₀ pos,sub_mul,sub_mul,div_mul_cancel₀ _ pos.ne',div_mul_cancel₀ _ pos.ne']
    linarith
  have hi : ∀ᶠ n : ℕ in atTop, (quotientBits n:ℝ)/n ≤ 1/2 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [div_le_iff₀ (by exact_mod_cast (show 0<n by omega) : 0<(n:ℝ))]
    have h : 2*quotientBits n ≤ n := by unfold quotientBits;omega
    have h' : 2*(quotientBits n:ℝ) ≤ n := by exact_mod_cast h
    linarith
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' _ tendsto_const_nhds lo hi
  simpa only [sub_zero] using ((tendsto_const_nhds (x:=(1/2:ℝ))).sub logzero).sub vanish

end Green51QuotientExamples
#print axioms Green51QuotientExamples.pair_bits
#print axioms Green51QuotientExamples.quotientBits
#print axioms Green51QuotientExamples.bits_fit
#print axioms Green51QuotientExamples.bits_budget
#print axioms Green51QuotientExamples.bits_ratio
