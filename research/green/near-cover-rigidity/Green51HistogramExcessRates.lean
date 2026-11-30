import Green51AtypicalCoverSamples
import Green51EmptyBinMenuUpper

/-! # Exponential suppression of atypical near-cover histograms -/

open scoped Pointwise

open Finset Real Filter Green51EmptyBinFrontier Green51ExactTilingMenus
namespace Green51NearCoverRigidity
open scoped Classical Topology
variable {G : ℕ → Type*} [∀ n,AddGroup (G n)] [∀ n,Fintype (G n)] [∀ n,DecidableEq (G n)]

theorem truncated_rate (a b : ℕ → ℕ) (menu : (n : ℕ) → Finset (Finset (G n))) (R : Finset ℕ)
    {t η σ ε ρ : ℝ} (tp : 0<t) (tu : t≤1) (sp : 0<σ) (ep : 0<ε) (tail : 1-event_mass t R+σ≤η)
    (ga : Tendsto a atTop atTop) (gb : Tendsto b atTop atTop)
    (order : ∀ᶠ n in atTop,Fintype.card (G n)=b n*a n) (shape : ∀ᶠ n in atTop,∀ A∈menu n,A.card=a n)
    (budget : ∀ᶠ n in atTop,log ((menu n).card+1:ℝ)≤(cost t+2*σ^2-ρ-ε)*b n) :
    ∀ᶠ n in atTop,fraction (menu n) (b n) t η≤exp (-ρ*b n) := by
  let C := (2:ℝ)^R.card
  have cp : 0<C := by dsimp [C];positivity
  have rate := (((tendsto_const_div_atTop_nhds_zero_nat (log C)).comp gb).add
    (logarithmic_rate.comp gb)).sub (correction_vanishes a b ga gb)
  have small := rate.eventually_lt_const (show (0:ℝ)+(-1)-0< -1+ε by linarith)
  filter_upwards [ga.eventually_gt_atTop 1,gb.eventually_gt_atTop 0,order,shape,budget,small] with n ar br ord shapes ent gap
  have dp := (correction_bound ar br).1
  have qp := hit_positive br
  have cap := finite_histogram (menu n) (by omega : 0<a n) br ord shapes tp tu sp R tail
  rw [ord] at cap
  have upper : fraction (menu n) (b n) t η≤C*((menu n).card+1)*hit_rate (b n)*
      exp (b n*(1-cost t-2*σ^2))/distinct_draw (b n*a n) (b n) := by
    apply (le_div_iff₀ dp).mpr
    rw [mul_comm (fraction _ _ _ _)]
    apply cap.trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right zero_le_one) cp.le) qp.le) (exp_pos _).le
  apply upper.trans
  apply (log_le_iff_le_exp (by positivity)).mp
  rw [log_div (by positivity) dp.ne',log_mul (by positivity) (exp_pos _).ne',
    log_mul (by positivity) qp.ne',log_mul cp.ne' (by positivity),log_exp]
  change log C/(b n:ℝ)+log (hit_rate (b n))/(b n:ℝ)-log (distinct_draw (b n*a n) (b n))/(b n:ℝ)< -1+ε at gap
  rw [←add_div,←sub_div,div_lt_iff₀ (by positivity)] at gap
  linarith only [gap,ent]

theorem interior_rate (a b : ℕ → ℕ) (menu : (n : ℕ) → Finset (Finset (G n)))
    {t η ε ρ : ℝ} (tp : 0<t) (tu : t≤1) (hp : 0<η) (ep : 0<ε)
    (ga : Tendsto a atTop atTop) (gb : Tendsto b atTop atTop)
    (order : ∀ᶠ n in atTop,Fintype.card (G n)=b n*a n) (shape : ∀ᶠ n in atTop,∀ A∈menu n,A.card=a n)
    (budget : ∀ᶠ n in atTop,log ((menu n).card+1:ℝ)≤(cost t+2*η^2-ρ-2*ε)*b n) :
    ∀ᶠ n in atTop,fraction (menu n) (b n) t η≤exp (-ρ*b n) := by
  let z := min (η/2) (ε/(4*η))
  have zp : 0<z := lt_min (by positivity) (by positivity)
  have small : z≤η/2 := min_le_left _ _
  have den : 0<4*η := by positivity
  have lim := (le_div_iff₀ den).mp (min_le_right (η/2) (ε/(4*η)))
  change z*(4*η)≤ε at lim
  obtain ⟨J,hJ⟩ := ((prefix_convergence tp).eventually_const_lt (show 1-z<1 by linarith)).exists
  apply truncated_rate a b menu (range J) tp tu (show 0<η-z by linarith) ep (by linarith) ga gb order shape
  apply budget.mono
  intro n h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  nlinarith only [lim,sq_nonneg z]

end Green51NearCoverRigidity

#print axioms Green51NearCoverRigidity.truncated_rate
#print axioms Green51NearCoverRigidity.interior_rate
