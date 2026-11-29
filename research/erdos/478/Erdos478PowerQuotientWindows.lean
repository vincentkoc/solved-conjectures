import Erdos478RationalQuotientPrimeCount

/-! # Polynomial growth of the denominator and the factorial window span -/
namespace Erdos478.AnchorQuotients
open Filter Topology Real
noncomputable section

def powerWindow (e : ℝ) (p : ℕ) := ⌊(p:ℝ)^e⌋₊

theorem powerWindow_mono {e : ℝ} (he : 0≤e) : Monotone (powerWindow e) :=
  fun _ _ le => Nat.floor_mono (rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr le) he)

theorem powerWindow_pos {e : ℝ} (he : 0≤e) {p : ℕ} (hp : 0<p) : 0<powerWindow e p := by
  apply Nat.le_floor
  simpa only [Nat.cast_one] using one_le_rpow (Nat.one_le_cast.mpr hp) he

theorem power_bound {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (exp : 4*a+5*b<1)
    {X : ℕ} (hx : 2≤X) :
    cost (powerWindow a X) (powerWindow b X)≤54*(X:ℝ)^(4*a+5*b)*log X := by
  let Q := powerWindow a X
  let H := powerWindow b X
  have x : (2:ℝ)≤X := by exact_mod_cast hx
  have xp : (0:ℝ)<X := by linarith
  have x1 : (1:ℝ)≤X := by linarith
  have q1 : (1:ℝ)≤Q := Nat.one_le_cast.mpr (powerWindow_pos ha (by omega))
  have h1 : (1:ℝ)≤H := Nat.one_le_cast.mpr (powerWindow_pos hb (by omega))
  have qpow : (Q:ℝ)≤(X:ℝ)^a := Nat.floor_le (rpow_nonneg xp.le _)
  have hpow : (H:ℝ)≤(X:ℝ)^b := Nat.floor_le (rpow_nonneg xp.le _)
  have qx : (Q:ℝ)≤X := qpow.trans ((rpow_le_rpow_of_exponent_le x1 (show a≤1 by linarith)).trans_eq (rpow_one _))
  have hx' : (H:ℝ)≤X := hpow.trans ((rpow_le_rpow_of_exponent_le x1 (show b≤1 by linarith)).trans_eq (rpow_one _))
  have size : (1:ℝ)≤(Q:ℝ)^2*(H:ℝ)^2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ q1) (one_le_pow₀ h1)
  have md : (1+2*((Q:ℝ)^2*(H:ℝ)^2))^2≤(3*((Q:ℝ)^2*(H:ℝ)^2))^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have l : log (2*(Q:ℝ)*H)≤3*log X := by
    have bd : 2*(Q:ℝ)*H≤(X:ℝ)^3 := by
      calc _≤(X:ℝ)*X*X := by gcongr
           _=_ := by ring
    simpa only [log_pow,Nat.cast_ofNat] using log_le_log (by positivity) bd
  have lnz : 0≤log (2*(Q:ℝ)*H) := log_nonneg (by nlinarith [one_le_mul_of_one_le_of_one_le q1 h1])
  have re (s : ℝ) (n : ℕ) : ((X:ℝ)^s)^n=(X:ℝ)^(s*n) := by rw [rpow_mul xp.le,rpow_natCast]
  change (1+2*((Q:ℝ)^2*(H:ℝ)^2))^2*(2*(H:ℝ)*log (2*(Q:ℝ)*H))≤_
  calc _≤(3*((Q:ℝ)^2*(H:ℝ)^2))^2*(2*(H:ℝ)*(3*log X)) := by gcongr
       _=54*(Q:ℝ)^4*(H:ℝ)^5*log X := by ring
       _≤54*((X:ℝ)^a)^4*((X:ℝ)^b)^5*log X := by
         have := log_nonneg x1
         gcongr
       _= _ := by
         rw [show 4*a+5*b=a*(4:ℕ)+b*(5:ℕ) by push_cast;ring,rpow_add xp,←re a 4,←re b 5]
         ring

theorem power_density {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (exp : 4*a+5*b<1) :
    Tendsto (fun X : ℕ => ((exceptional (powerWindow a) (powerWindow b) X).card:ℝ)/X.primeCounting)
      atTop (𝓝 0) := by
  apply exact_density (powerWindow_mono ha) (powerWindow_mono hb)
    ((eventually_ge_atTop 1).mono fun _ hx => powerWindow_pos ha hx)
    ((eventually_ge_atTop 1).mono fun _ hx => powerWindow_pos hb hx)
  have decay := (isLittleO_log_rpow_atTop (sub_pos.mpr exp)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have lim : Tendsto (fun X : ℕ => 54*(log (X:ℝ)/(X:ℝ)^(1-(4*a+5*b)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using decay.const_mul 54
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
  · filter_upwards [eventually_ge_atTop 2] with X hx
    have q : (1:ℝ)≤powerWindow a X := Nat.one_le_cast.mpr (powerWindow_pos ha (by omega))
    have h : (1:ℝ)≤powerWindow b X := Nat.one_le_cast.mpr (powerWindow_pos hb (by omega))
    have l : 0≤log (2*(powerWindow a X:ℝ)*powerWindow b X) :=
      log_nonneg (by nlinarith [one_le_mul_of_one_le_of_one_le q h])
    unfold cost
    positivity
  · filter_upwards [eventually_ge_atTop 2] with X hx
    have pos : (0:ℝ)<X := Nat.cast_pos.mpr (by omega)
    let e := 4*a+5*b
    have recombine : (X:ℝ)^e*(X:ℝ)^(1-e)=X := by rw [←rpow_add pos,show e+(1-e)=1 by ring,rpow_one]
    change cost _ _/X≤54*(log (X:ℝ)/(X:ℝ)^(1-e))
    rw [←mul_div_assoc,div_le_div_iff₀ pos (rpow_pos_of_pos pos _)]
    calc _≤(54*(X:ℝ)^e*log X)*(X:ℝ)^(1-e) := mul_le_mul_of_nonneg_right (power_bound ha hb exp hx) (rpow_nonneg pos.le _)
         _=54*log (X:ℝ)*X := by linear_combination (54*log (X:ℝ))*recombine

/-- A polynomial count of exceptional primes, uniform in every reduced anchor in the boxes. -/
theorem power_exception_count {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (ep : 0<4*a+5*b)
    (exp : 4*a+5*b<1) {X : ℕ} (hx : 2≤X) :
    ((exceptional (powerWindow a) (powerWindow b) X).card:ℝ)≤
      (1+54/(4*a+5*b))*(X:ℝ)^(4*a+5*b)+1 := by
  classical
  let e := 4*a+5*b
  let Y := (X:ℝ)^e
  let S := exceptional (powerWindow a) (powerWindow b) X
  let small := S.filter fun p : ℕ => (p:ℝ)<Y
  let large := S.filter fun p : ℕ => Y≤(p:ℝ)
  have xpos : (0:ℝ)<X := Nat.cast_pos.mpr (by omega)
  have logp : 0<log (X:ℝ) := log_pos (Nat.one_lt_cast.mpr (by omega))
  have yp : 0<Y := rpow_pos_of_pos xpos _
  have low : small⊆Finset.range (⌊Y⌋₊+1) := by
    intro p m
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (Finset.mem_filter.mp m).2.le))
  have lowr : (small.card:ℝ)≤Y+1 := by
    have n := Finset.card_le_card low
    rw [Finset.card_range] at n
    calc (small.card:ℝ)≤(⌊Y⌋₊:ℝ)+1 := by exact_mod_cast n
         _≤_ := by linarith [Nat.floor_le yp.le]
  have high := (high_count (powerWindow_mono ha) (powerWindow_mono hb)
    (powerWindow_pos ha (by omega : 0<X)) (powerWindow_pos hb (by omega : 0<X)) yp).trans
    (power_bound ha hb exp hx)
  change (large.card:ℝ)*log ((X:ℝ)^e)≤54*Y*log X at high
  rw [log_rpow xpos] at high
  have highr : (large.card:ℝ)≤54/e*Y := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ep]
    exact (mul_le_mul_iff_left₀ logp).mp (by linarith only [high] : (large.card:ℝ)*e*log X≤54*Y*log X)
  have cover : S⊆small∪large := by
    intro p m
    rcases lt_or_ge (p:ℝ) Y with lt | ge
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨m,lt⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨m,ge⟩)
  have size : (S.card:ℝ)≤small.card+large.card := by
    exact_mod_cast (Finset.card_le_card cover).trans (Finset.card_union_le ..)
  change (S.card:ℝ)≤(1+54/e)*Y+1
  linarith only [size,lowr,highr]

#print axioms power_exception_count

#print axioms power_density
end
end Erdos478.AnchorQuotients
