import Erdos66MovingCharacters
import Erdos66GaussianMomentFunctional

/-! Polynomial tests combine finitely many radial or twisted moments. -/

open Filter Finset Real Polynomial AdditiveCombinatorics Erdos66UniformDiscLaw
  Erdos66AbelSquareIdentity Erdos66RadialMoments Erdos66MovingCharacters
  Erdos66GaussianMomentFunctional
open scoped Topology

namespace Erdos66PolynomialSpectralTests

noncomputable def coord (N n : ℕ) := radius 1 N ^ n

noncomputable def weight (A : Set ℕ) (N : ℕ) (w : ℂ) (p : ℝ[X]) (n : ℕ) :=
  term A w n * ((coord N n * p.eval (coord N n) : ℝ) : ℂ)

noncomputable def probe (A : Set ℕ) (N : ℕ) (w : ℂ) (p : ℝ[X]) :=
  ∑ k∈range (p.natDegree+1), (p.coeff k:ℂ) * series A ((radius ((k:ℝ)+1) N:ℂ)*w)

theorem coordinate_power (N n k : ℕ) :
    (coord N n)^(k+1) = (radius ((k:ℝ)+1) N)^n := by
  simp only [coord,radius,←exp_nat_mul]
  congr 1
  push_cast
  ring

theorem hasSum_weight (A : Set ℕ) {N : ℕ} (np : 0<N) {w : ℂ} (unit : ‖w‖=1)
    (p : ℝ[X]) : HasSum (weight A N w p) (probe A N w p) := by
  classical
  have h (k : ℕ) : ‖(radius ((k:ℝ)+1) N:ℂ)*w‖<1 := by
    obtain ⟨pos,lt,_,_⟩ := radius_bounds (show 0<(k:ℝ)+1 by positivity) np
    simpa only [norm_mul,unit,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos] using lt
  apply (hasSum_sum (s:=range (p.natDegree+1)) (fun k _ =>
    ((norm_summable A (h k)).of_norm.hasSum.mul_left (p.coeff k:ℂ)))).congr_fun
  intro n
  by_cases a : n∈A
  · simp only [weight,term,if_pos a,mul_pow,eval_eq_sum_range,Complex.ofReal_mul,
      Complex.ofReal_sum,Complex.ofReal_pow,mul_sum]
    apply sum_congr rfl
    intro k _
    have e := congrArg Complex.ofReal (coordinate_power N n k)
    simp only [Complex.ofReal_pow,pow_succ] at e
    rw [←e]
    push_cast
    ring
  · simp [weight,term,a]

theorem real_series (A : Set ℕ) {r : ℝ} (rp : 0≤r) :
    series A (r:ℂ) = (‖series A (r:ℂ)‖:ℝ) := by
  classical
  let S := ∑' n : ℕ, if n∈A then r^n else 0
  have pos : 0≤S := tsum_nonneg fun n => by split_ifs <;> positivity
  have a : (S:ℂ)=series A (r:ℂ) := by
    rw [series]
    dsimp [S]
    rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    by_cases h : n∈A <;> simp [term,h]
  rw [←a,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg pos]

noncomputable def factor (c : ℝ) := 2*sqrt (|c|/π)

theorem coefficient (c : ℝ) (k : ℕ) :
    sqrt (|c|/((k:ℝ)+1)) = factor c * (sqrt (π/((k:ℝ)+1))/2) := by
  unfold factor
  rw [sqrt_div (abs_nonneg _),sqrt_div (abs_nonneg _),sqrt_div pi_pos.le]
  field_simp [ne_of_gt (sqrt_pos.mpr pi_pos)]

theorem radial_polynomial {A : Set ℕ} {c : ℝ}
    (law : Tendsto (fun n : ℕ => (sumRep A n:ℝ)/log n) atTop (𝓝 c)) (p : ℝ[X]) :
    Tendsto (fun N => probe A N 1 p/(sqrt (scale N):ℝ)) atTop (𝓝 ((factor c * value p : ℝ):ℂ)) := by
  have lim (k : ℕ) : Tendsto (fun N => series A (radius ((k:ℝ)+1) N:ℂ)/(sqrt (scale N):ℝ))
      atTop (𝓝 (sqrt (|c|/((k:ℝ)+1)):ℂ)) := by
    have root := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (radial_norm (by positivity : 0<(k:ℝ)+1) law)
    apply root.congr
    intro N
    simpa only [Function.comp_apply,Complex.ofReal_div] using congrArg
      (fun z:ℂ => z/(sqrt (scale N):ℝ)) (real_series A (r:=radius ((k:ℝ)+1) N) (exp_pos _).le).symm
  simp only [probe,mul_one,sum_div,mul_div_assoc]
  have h := tendsto_finsetSum (range (p.natDegree+1)) (fun k _ => (lim k).const_mul (p.coeff k:ℂ))
  convert h using 2
  rw [evaluate,mul_sum,Complex.ofReal_sum]
  apply sum_congr rfl
  intro k _
  rw [coefficient]
  push_cast
  ring

theorem minor_polynomial {A : Set ℕ} {c : ℝ}
    (law : Tendsto (fun n : ℕ => (sumRep A n:ℝ)/log n) atTop (𝓝 c))
    {w : ℕ → ℂ} (unit : ∀ N, ‖w N‖=1)
    (far : Tendsto (fun N : ℕ => (N:ℝ)*‖1-w N‖) atTop atTop) (p : ℝ[X]) :
    Tendsto (fun N => probe A N (w N) p/(sqrt (scale N):ℝ)) atTop (𝓝 0) := by
  simp only [probe,sum_div,mul_div_assoc]
  simpa using tendsto_finsetSum (range (p.natDegree+1)) (fun k _ =>
    (minor (by positivity : 0<(k:ℝ)+1) law unit far).const_mul (p.coeff k:ℂ))

end Erdos66PolynomialSpectralTests
