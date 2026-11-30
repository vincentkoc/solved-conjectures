import BalancedPrimeFiniteCount

/-! # Logarithmic window and sieve cutoffs for balanced prime indices -/

open Real Filter
namespace BalancedPrimes.WindowCount

noncomputable def spanPower (k : ℕ) : ℝ := 1+1/(2*(k:ℝ))
noncomputable def sievePower (k : ℕ) : ℝ := 1/(16*(2*(k:ℝ)+1))

theorem span_identity {k : ℕ} (hk : 0<k) :
    spanPower k * ((2*k-1:ℕ):ℝ) + spanPower k = ((2*k+1:ℕ):ℝ) := by
  have h : 1 ≤ 2*k := by omega
  unfold spanPower
  push_cast [Nat.cast_sub h]
  field_simp
  <;> ring

theorem log_power_le {a b : ℝ} (hb : 0<b) :
    ∀ᶠ x : ℝ in atTop, (log x)^a ≤ x^b := by
  have h := (isLittleO_log_rpow_rpow_atTop a hb).bound (by norm_num : (0:ℝ)<1)
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with x hx hx1
  simpa [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (log_nonneg hx1) a),
    abs_of_nonneg (rpow_nonneg (by linarith : 0 ≤ x) b)] using hx

theorem choose_sieve (k : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∃ z : ℕ, 1<z ∧ (z^(4*(2*k+1)))^4 ≤ X ∧
      log (X:ℝ) ≤ (16*(2*(k:ℝ)+1))*log ((z:ℝ)+1) ∧
      ((z:ℝ)+1)*(log X)^spanPower k ≤ 2*X := by
  let b := sievePower k
  let d : ℝ := 16*(2*(k:ℝ)+1)
  have dp : 0<d := by dsimp [d]; positivity
  have bp : 0<b := by dsimp [b,sievePower]; positivity
  have bd : b*d=1 := by change 1/d*d=1; field_simp
  have bhalf : b ≤ 1/2 := by
    change 1/d ≤ 1/2
    exact one_div_le_one_div_of_le (by norm_num) (by dsimp [d]; linarith only [Nat.cast_nonneg (α:=ℝ) k])
  have toInf := (tendsto_rpow_atTop bp).comp tendsto_natCast_atTop_atTop
  filter_upwards [toInf.eventually_ge_atTop 2,eventually_ge_atTop (2:ℕ),
    tendsto_natCast_atTop_atTop.eventually (log_power_le (a:=spanPower k) (by norm_num : (0:ℝ)<1/2))]
      with X big hx logb
  let z := ⌊(X:ℝ)^b⌋₊
  have xp : 0<(X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have x1 : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have flo : (z:ℝ) ≤ (X:ℝ)^b := Nat.floor_le (rpow_nonneg xp.le _)
  have ceil : (X:ℝ)^b < (z:ℝ)+1 := Nat.lt_floor_add_one _
  have cast : ((4*(2*k+1)*4:ℕ):ℝ)=d := by dsimp [d]; push_cast; ring
  refine ⟨z,(show 2 ≤ z from Nat.le_floor (by exact_mod_cast big)),
    ?_,?_,?_⟩
  · have h := pow_le_pow_left₀ (Nat.cast_nonneg z) flo (4*(2*k+1)*4)
    rw [← rpow_mul_natCast xp.le,cast,bd,rpow_one,pow_mul] at h
    exact_mod_cast h
  · have c := log_le_log (rpow_pos_of_pos xp _) ceil.le
    rw [log_rpow xp] at c
    have := mul_le_mul_of_nonneg_right c dp.le
    change log (X:ℝ) ≤ d*log ((z:ℝ)+1)
    calc
      _ = (b*log (X:ℝ))*d := by rw [mul_right_comm,bd,one_mul]
      _ ≤ _ := by linarith only [this]
  · have xb := rpow_le_rpow_of_exponent_le x1 bhalf
    have root : 1 ≤ (X:ℝ)^((1:ℝ)/2) := one_le_rpow x1 (by norm_num)
    have a : (z:ℝ)+1 ≤ 2*(X:ℝ)^((1:ℝ)/2) := by linarith only [flo,xb,root]
    have c := mul_le_mul a logb (rpow_nonneg (log_nonneg x1) _) (by positivity)
    calc
      _ ≤ _ := c
      _ = _ := by rw [mul_assoc,← rpow_add xp]; norm_num

theorem choose_span (k : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∃ H : ℕ, 0<H ∧ (log X)^spanPower k ≤ H ∧
      (H+1:ℝ) ≤ 3*(log X)^spanPower k ∧
      1+log (max H (2*(2*k+1))+1:ℕ) ≤ (4+spanPower k)*(1+log (log X)) := by
  let a := spanPower k
  have ap : 0<a := by dsimp [a,spanPower]; positivity
  have ltend := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have atnd := (tendsto_rpow_atTop ap).comp ltend
  filter_upwards [ltend.eventually_ge_atTop 1,
    atnd.eventually_ge_atTop (2*(2*k+1):ℕ)] with X hl hb
  let L := log (X:ℝ)
  change 1 ≤ L at hl
  let H := ⌈L^a⌉₊
  have h1 : 1 ≤ L^a := one_le_rpow hl ap.le
  have hle : L^a ≤ (H:ℝ) := Nat.le_ceil _
  have hceil : (H:ℝ)<L^a+1 := Nat.ceil_lt_add_one (rpow_nonneg (by linarith : 0 ≤ L) a)
  have dom : 2*(2*k+1) ≤ H := by exact_mod_cast hb.trans hle
  have up : (H+1:ℝ) ≤ 3*L^a := by linarith only [hceil,h1]
  refine ⟨H,by omega,hle,up,?_⟩
  rw [max_eq_left dom,Nat.cast_add,Nat.cast_one]
  have le := log_le_log (by positivity : 0<(H+1:ℝ)) up
  rw [log_mul (by norm_num) (rpow_pos_of_pos (by linarith : 0<L) _).ne',log_rpow (by linarith : 0<L)] at le
  have small := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
  change 1+log ((H:ℝ)+1) ≤ (4+a)*(1+log L)
  linarith only [le,small,log_nonneg hl,ap]

end BalancedPrimes.WindowCount

#print axioms BalancedPrimes.WindowCount.span_identity
#print axioms BalancedPrimes.WindowCount.log_power_le
#print axioms BalancedPrimes.WindowCount.choose_sieve
#print axioms BalancedPrimes.WindowCount.choose_span
