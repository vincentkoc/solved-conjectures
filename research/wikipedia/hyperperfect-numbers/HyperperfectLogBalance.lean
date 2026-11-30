import HyperperfectTiltedEulerProduct

/-! # Balancing the two exponential error terms -/

open Real
namespace HyperperfectNumber.Population

theorem balance_parameters {u x k y : ℝ} (hu : 200 ≤ u) (huge : 51200 ≤ log u)
    (ex : exp u = x) (klo : u/200 ≤ k) (khi : k ≤ u/100) (ktwo : 2 ≤ k)
    (ys : log y ≤ 2*(x/k)) (yp : 1 ≤ y) :
    let v := x/k
    let L := log u/2
    let d := L/(2*v)
    0 ≤ d ∧ d ≤ 1/2 ∧ d*log y ≤ L ∧
    -d*x + 4*exp 1*log (1+log y)+8*exp L*L ≤ -(u*log u)/1600 ∧
    -(v/2) ≤ -(u*log u)/1600 := by
  let v := x/k
  let L := log u/2
  let d := L/(2*v)
  change 0 ≤ d ∧ d ≤ 1/2 ∧ d*log y ≤ L ∧
    -d*x+4*exp 1*log (1+log y)+8*exp L*L ≤ -(u*log u)/1600 ∧
    -(v/2) ≤ -(u*log u)/1600
  have up : 0 < u := by linarith
  have kp : 0 < k := by linarith
  have xp : 0 < x := ex ▸ exp_pos u
  have vp : 0 < v := div_pos xp kp
  have lp : 0 ≤ L := by dsimp [L]; linarith
  have id : v*k=x := div_mul_cancel₀ _ kp.ne'
  have vlarge : u^2 ≤ v := by
    apply (le_div_iff₀ kp).mpr
    have cubic := Real.pow_div_factorial_le_exp u up.le 3
    norm_num [Nat.factorial] at cubic
    rw [ex] at cubic
    nlinarith only [cubic,pow_nonneg up.le 3,mul_nonneg (sq_nonneg u) (sub_nonneg.mpr khi)]
  have lu := log_le_sub_one_of_pos up
  have ll : L ≤ v := by dsimp [L]; nlinarith only [lu,hu,vlarge,sq_nonneg (u-1)]
  have dp : 0 ≤ d := div_nonneg lp (by positivity)
  have dh : d ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*v)).mpr
    linarith
  have dc : d*(2*v)=L := div_mul_cancel₀ _ (by positivity)
  have dy := (mul_le_mul_of_nonneg_left ys dp).trans_eq dc
  have dx : d*x=L*k/2 := by
    rw [←id,←dc]
    ring
  have yx : log y ≤ x := by
    rw [←id]; exact ys.trans (by nlinarith only [mul_nonneg vp.le (sub_nonneg.mpr ktwo)])
  have ux : log x = u := by rw [←ex,log_exp]
  have xone : 1 ≤ x := by linarith [add_one_le_exp u]
  have logy : log (1+log y) ≤ 2*u := by
    have b := log_le_log (by linarith [log_nonneg yp] : 0<1+log y) (by linarith : 1+log y ≤ 2*x)
    rw [log_mul (by norm_num) xp.ne',ux] at b
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have cost : exp L*L ≤ u := by
    have hL : L ≤ exp L := by linarith [add_one_le_exp L]
    calc
      _ ≤ exp L*exp L := mul_le_mul_of_nonneg_left hL (exp_pos _).le
      _ = exp (log u) := by rw [←exp_add]; congr 1; dsimp [L]; ring
      _ = u := exp_log up
  have negterm : (u*log u)/800 ≤ d*x := by
    rw [dx]
    have cmp := mul_le_mul_of_nonneg_left klo lp
    dsimp [L] at cmp ⊢
    linarith
  have logcost : 4*exp 1*log (1+log y) ≤ 24*u := by
    have p := mul_le_mul_of_nonneg_left logy (by positivity : 0≤4*exp 1)
    have q := mul_le_mul_of_nonneg_right exp_one_lt_three.le up.le
    linarith
  refine ⟨dp,dh,dy,?_,?_⟩
  · nlinarith only [negterm,logcost,cost,mul_nonneg up.le (sub_nonneg.mpr huge)]
  · nlinarith only [vlarge,up.le,mul_nonneg up.le (sub_nonneg.mpr lu),sq_nonneg u]

end HyperperfectNumber.Population

#print axioms HyperperfectNumber.Population.balance_parameters
