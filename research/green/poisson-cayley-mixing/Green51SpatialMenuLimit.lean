import Green51SpatialMenuProbability
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Exponential tails after testing all characters at finitely many occupancies -/

open scoped Pointwise

open Finset Filter Topology Real Green53BasisHoles Green51SlicePoissonHistogram
namespace Green51PoissonCayleyMixing
open scoped Classical Pointwise

theorem observation_scale (d s : ℕ→ℕ) (gs : Tendsto s atTop atTop) {K : ℝ} (kp : 0<K)
    (budget : ∀ᶠ k in atTop, (s k:ℝ)^2≤K*(2:ℝ)^(d k)) :
    Tendsto (fun k => (2:ℝ)^(d k)/(s k:ℝ)) atTop atTop := by
  have g : Tendsto (fun k => (s k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp gs
  apply tendsto_atTop_mono' atTop _ (g.atTop_div_const kp)
  filter_upwards [budget,(tendsto_atTop.mp gs) 1] with k h sp
  rw [div_le_div_iff₀ kp (show (0:ℝ)< s k by exact_mod_cast sp)]
  nlinarith only [h]

theorem quadratic_cover {N s K : ℝ} (np : 0<N) (sp : 0< s) (budget : s^2≤K*N) :
    N≤K*(N/s)^2 := by
  rw [div_pow,←mul_div_assoc,le_div_iff₀ (sq_pos_of_pos sp)]
  nlinarith only [mul_le_mul_of_nonneg_left budget np.le]

theorem menu_rate (d s : ℕ→ℕ) (gs : Tendsto s atTop atTop)
    (room : ∀ᶠ k in atTop,s k≤2^(d k)) {K : ℝ} (kp : 0<K)
    (budget : ∀ᶠ k in atTop,(s k:ℝ)^2≤K*(2:ℝ)^(d k)) (m : ℕ) {δ : ℝ} (dp : 0<δ) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ k in atTop,
      ((menu_failures (d k) (s k) m (δ*(2:ℝ)^(d k))).card:ℝ)/((2^(d k)).choose (s k):ℝ)≤
      C*exp (-c*((2:ℝ)^(d k)/(s k:ℝ))) := by
  let η := min 1 (δ/(4*K))
  have hp : 0<η := lt_min (by norm_num) (by positivity)
  have small : 4*η*K≤δ := by
    have h := (le_div_iff₀ (show 0<4*K by positivity)).mp (min_le_right 1 (δ/(4*K)))
    dsimp only [η];linarith only [h]
  let c := η*δ/8
  have cp : 0<c := by dsimp [c];positivity
  have prim : Tendsto (fun x : ℝ => x^2*exp (-c*x)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2:ℕ) c cp
  have lim := (prim.comp (observation_scale d s gs kp budget)).const_mul K
  rw [mul_zero] at lim
  have dom := lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  refine ⟨c,2*((m:ℝ)+1),cp,by positivity,?_⟩
  filter_upwards [dom,budget,room,(tendsto_atTop.mp gs) 1] with k hh sz feasible sp
  let N := (2:ℝ)^(d k)
  let x := N/(s k:ℝ)
  change K*(x^2*exp (-c*x))<1 at hh
  have big := quadratic_cover (N:=N) (by dsimp [N];positivity) (show (0:ℝ)< s k by exact_mod_cast sp) sz
  have dom' : N*exp (-c*x)≤1 :=
    (mul_le_mul_of_nonneg_right big (exp_pos _).le).trans (by linarith only [hh])
  have eq : -(η*δ/4)*x= -c*x+ -c*x := by dsimp [c];ring
  have start := menu_bound feasible sp (m:=m) dp hp (min_le_left ..) small sz
  change _≤(N*m)*(2*exp (-(η*δ/4)*x)) at start
  rw [eq,exp_add] at start
  apply start.trans
  calc _ = (2*m*(N*exp (-c*x)))*exp (-c*x) := by ring
       _ ≤ (2*m*1)*exp (-c*x) := by gcongr
       _ ≤ _ := by apply mul_le_mul_of_nonneg_right _ (exp_pos _).le;linarith

theorem menu_limit (d s : ℕ→ℕ) (gs : Tendsto s atTop atTop)
    (room : ∀ᶠ k in atTop,s k≤2^(d k)) {K : ℝ} (kp : 0<K)
    (budget : ∀ᶠ k in atTop,(s k:ℝ)^2≤K*(2:ℝ)^(d k)) (m : ℕ) {δ : ℝ} (dp : 0<δ) :
    Tendsto (fun k => ((menu_failures (d k) (s k) m (δ*(2:ℝ)^(d k))).card:ℝ)/
      ((2^(d k)).choose (s k):ℝ)) atTop (𝓝 0) := by
  obtain ⟨c,C,cp,_,b⟩ := menu_rate d s gs room kp budget m dp
  have decay := Real.tendsto_exp_atBot.comp ((observation_scale d s gs kp budget).const_mul_atTop_of_neg (neg_lt_zero.mpr cp))
  have lim := decay.const_mul C
  rw [mul_zero] at lim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim _ b
  exact Eventually.of_forall fun k => by positivity

end Green51PoissonCayleyMixing

#print axioms Green51PoissonCayleyMixing.observation_scale
#print axioms Green51PoissonCayleyMixing.quadratic_cover
#print axioms Green51PoissonCayleyMixing.menu_rate
#print axioms Green51PoissonCayleyMixing.menu_limit
