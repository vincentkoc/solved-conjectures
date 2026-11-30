import HyperperfectSieveScale
import HyperperfectLogBalance
import HyperperfectSmoothContribution
import HyperperfectDivisorCutoff

/-! # A count of hyperperfect integers uniform over all indices -/

open Finset Filter Real
namespace HyperperfectNumber.Population

theorem population_estimate {X : ℕ} (large : 200 ≤ log (log X))
    (growth : 51200 ≤ log (log (log X))) :
    let u := log (log X)
    ((population X).card:ℝ) ≤ 3*X*exp (-(u*log u)/1600) := by
  let x := log (X:ℝ)
  let u := log x
  obtain ⟨K,two,lo,hi,cut⟩ := divisor_exponent large
  have hp : 0 < X := (Nat.two_pow_pos _).trans_le cut
  have xp : 0 < (X:ℝ) := by exact_mod_cast hp
  have xone : 1 < X := (by decide : 1 < 2).trans_le
    ((Nat.le_self_pow (by positivity) 2).trans cut)
  have xpos : 0 < x := log_pos (by exact_mod_cast xone)
  have kr : (2:ℝ) ≤ K := by exact_mod_cast two
  have kp : 0 < (K:ℝ) := by linarith
  have ex : exp u=x := exp_log xpos
  let v := x/K
  have vp : 0 < v := div_pos xpos kp
  have vb : 2 ≤ v := by
    apply (le_div_iff₀ kp).mpr
    have b := add_one_le_exp u
    change (K:ℝ) ≤ u/100 at hi
    rw [ex] at b
    change 200 ≤ u at large
    linarith
  obtain ⟨Y,hy,yx,low,top⟩ := smooth_cutoff two xp vb
  let L := log u/2
  let d := L/(2*v)
  have params := balance_parameters large growth ex lo hi kr top
    (by linarith [Nat.cast_nonneg (α:=ℝ) Y] : 1 ≤ (Y:ℝ)+1)
  change 0≤d ∧ d≤1/2 ∧ d*log ((Y:ℝ)+1) ≤ L ∧
    -d*x+4*exp 1*log (1+log ((Y:ℝ)+1))+8*exp L*L ≤ -(u*log u)/1600 ∧
    -(v/2) ≤ -(u*log u)/1600 at params
  obtain ⟨dp,dh,dy,negS,negR⟩ := params
  have rough := uniform_population_bound (show 0<Y by omega) yx (show 0<K by omega) cut
  have smooth := smooth_population_bound hp (show 2≤Y+1 by omega) dp dh
    (by simpa only [Nat.cast_add,Nat.cast_one] using dy)
  simp only [Nat.cast_add,Nat.cast_one] at smooth
  let target := (X:ℝ)*exp (-(u*log u)/1600)
  have s : ((Nat.smoothNumbersUpTo X (Y+1)).card:ℝ) ≤ target :=
    smooth.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr negS) xp.le)
  have yp : 0 < (Y:ℝ) := by exact_mod_cast (show 0<Y by omega)
  have b : (X:ℝ)/Y ≤ X*exp (-v) := by
    rw [exp_neg,←div_eq_mul_inv]
    exact div_le_div_of_nonneg_left xp.le (exp_pos _) low
  have b' : (X:ℝ)/Y ≤ target := b.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by linarith only [vp,negR])) xp.le)
  have b'' : (X:ℝ)/Y*exp (log X/(2*(K:ℝ))) ≤ target := by
    have half : log X/(2*(K:ℝ)) = v/2 := by dsimp [v,x]; ring
    rw [half]
    calc
      _ ≤ (X:ℝ)*exp (-v)*exp (v/2) := mul_le_mul_of_nonneg_right b (exp_pos _).le
      _ = (X:ℝ)*exp (-(v/2)) := by rw [mul_assoc,←exp_add]; ring_nf
      _ ≤ target := mul_le_mul_of_nonneg_left (exp_le_exp.mpr negR) xp.le
  change ((population X).card:ℝ) ≤ 3*X*exp (-(u*log u)/1600)
  calc
    _ ≤ _ := rough
    _ ≤ target+target+target := add_le_add (add_le_add s b') b''
    _ = _ := by dsimp [target]; ring

theorem uniform_logarithmic_decay : ∀ᶠ X : ℕ in atTop,
    let u := log (log X)
    ((population X).card:ℝ) ≤ 3*X*exp (-(u*log u)/1600) := by
  have t : Tendsto (fun X : ℕ ↦ log (log X)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [t.eventually_ge_atTop 200,(tendsto_log_atTop.comp t).eventually_ge_atTop 51200]
    with X large growth
  exact population_estimate large growth

end HyperperfectNumber.Population

#print axioms HyperperfectNumber.Population.population_estimate
#print axioms HyperperfectNumber.Population.uniform_logarithmic_decay
