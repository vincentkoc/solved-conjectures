import ColossalHigherLevels
import Mathlib.NumberTheory.Chebyshev

/-! A dearth of exceptional prime ratios with a uniform finite square-root bound. -/

set_option pp.fullNames true

open Real Finset

namespace ColossallyAbundantNumber.PrimeTransitions

private theorem square_level {X : ℕ} {t : ℝ} (ht : 1<t) (eqn : t^48=(X:ℝ)) :
    ((Nat.sqrt (2*(X+1))).primeCounting:ℝ)*log X ≤ 60*t^24 := by
  have tp : 0<t := by linarith
  have tx : 1≤(X:ℝ) := eqn ▸ one_le_pow₀ ht.le
  have lg : log X=48*log t := by rw [←eqn,log_pow]; norm_num
  have tlog := log_pos ht
  have twolog : 0 < log 2 := log_pos (by norm_num)
  have xl : 0 < log (X:ℝ) := lg ▸ (by positivity)
  let y := 4*t^24
  have yp : 1<y := by dsimp [y]; linarith [one_le_pow₀ (n:=24) ht.le]
  have sy : √y=2*t^12 := by
    rw [show y=(2*t^12)^2 by dsimp [y]; ring,sqrt_sq (by positivity)]
  have ly : log √y = log 2+12*log t := by rw [sy,log_mul (by norm_num) (pow_ne_zero _ tp.ne'),log_pow]; norm_num
  have yl : 0<log √y := by rw [ly]; positivity
  have input : Nat.sqrt (2*(X+1)) ≤ ⌊y⌋₊ := by
    apply Nat.le_floor
    apply Real.nat_sqrt_le_real_sqrt.trans
    apply Real.sqrt_le_iff.mpr ⟨by dsimp [y]; positivity,?_⟩
    push_cast
    rw [show y^2=16*t^48 by dsimp [y]; ring,eqn]
    linarith
  have pc : ((Nat.sqrt (2*(X+1))).primeCounting:ℝ) ≤ (⌊y⌋₊.primeCounting:ℝ) := by
    exact_mod_cast Nat.monotone_primeCounting input
  have estimate := (pc.trans (Chebyshev.pi_le_log4_mul_div yp))
  have l₂ := log_nonneg (by norm_num : (1:ℝ)≤2)
  have l₄ := log_le_sub_one_of_pos (by norm_num : 0<(4:ℝ))
  norm_num at l₄
  have frac : (log 4*y/log √y)*log X ≤ 4*(log 4*y) := by
    calc
      _ ≤ (log 4*y/log √y)*(4*log √y) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith only [lg,ly,l₂]
      _ = _ := by field_simp
  have ls := log_multiple_le_power tp 12
  norm_num at ls
  have rem : √y*log X ≤ 8*t^24 := by
    rw [sy]
    calc
      _ ≤ (2*t^12)*(4*t^12) := mul_le_mul_of_nonneg_left (by linarith only [lg,ls]) (by positivity)
      _ = _ := by ring
  have lc : 4*(log 4*y) ≤ 48*t^24 := by
    dsimp [y]
    nlinarith only [mul_le_mul_of_nonneg_right l₄ (by positivity : 0≤t^24)]
  have res := mul_le_mul_of_nonneg_right estimate xl.le
  rw [add_mul] at res
  linarith only [res,frac,rem,lc,show 0≤t^24 by positivity]

/-- For every X ≥ 2, the number of primes ≤ X not realized as a consecutive coprime
first-prime ratio is at most 8000 √X / log X. -/
theorem quantitative_exceptions {X : ℕ} (hX : 2≤X) :
    ((exceptions X).card:ℝ)*log X ≤ 8000*√(X:ℝ) := by
  let t := (X:ℝ)^(((48:ℕ):ℝ)⁻¹)
  have xr : 1<(X:ℝ) := by exact_mod_cast (show 1<X by omega)
  have ht : 1<t := Real.one_lt_rpow xr (by norm_num)
  have tp : 0<t := by linarith
  have eqn : t^48=(X:ℝ) := Real.rpow_inv_natCast_pow (by positivity) (by decide : (48:ℕ)≠0)
  have sx : √(X:ℝ)=t^24 := by
    rw [←eqn,show t^48=(t^24)^2 by ring,sqrt_sq (by positivity)]
  have lg : log X=48*log t := by rw [←eqn,log_pow]; norm_num
  have l := log_multiple_le_power tp 4
  norm_num at l
  have lx : log X ≤ 12*t^4 := by linarith only [lg,l]
  have far := higher_estimate ht.le eqn
  have prod := mul_le_mul far lx (log_pos xr).le (by positivity)
  have tail : ((cubicBound X:ℝ)*(levelBound X:ℝ))*log X ≤ 7200*t^24 :=
    prod.trans_eq (by ring)
  have root := square_level ht eqn
  have sm : t^4 ≤ t^24 := pow_le_pow_right₀ ht.le (by decide)
  have all : ((exceptions X).card:ℝ) ≤ 1 + ((Nat.sqrt (2*(X+1))).primeCounting:ℝ) +
      (cubicBound X:ℝ)*(levelBound X:ℝ) := by exact_mod_cast finite_exceptions X
  have res := mul_le_mul_of_nonneg_right all (log_pos xr).le
  rw [add_mul,add_mul,one_mul] at res
  rw [sx]
  linarith only [res,lx,sm,tail,root,show 0≤t^24 by positivity]

end ColossallyAbundantNumber.PrimeTransitions

#print axioms ColossallyAbundantNumber.PrimeTransitions.quantitative_exceptions
