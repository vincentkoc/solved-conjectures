import Erdos66IntervalMomentInversion

/-! Every logarithmic representation law forces a sharp counting
asymptotic and cancellation of the exponential sum at moving frequencies. -/

open Filter Finset Real Polynomial AdditiveCombinatorics Erdos66AbelSquareIdentity
  Erdos66UniformDiscLaw Erdos66PolynomialSpectralTests Erdos66GaussianMomentFunctional
  Erdos66IntervalMomentInversion Erdos66GaussianCutoffSandwich Erdos66ExponentialTests
open scoped Topology

namespace Erdos66HardCutoffProfile

theorem brackets (c : ℝ) {τ : ℝ} (tp : 0<τ) :
    ∃ l h : ℝ[X], (∀ u ∈ Set.Icc (0:ℝ) 1,
      u*l.eval u ≤ step (node 1) u ∧ step (node 1) u ≤ u*h.eval u) ∧
      Erdos66PolynomialSpectralTests.factor c-τ < Erdos66PolynomialSpectralTests.factor c * value l ∧ Erdos66PolynomialSpectralTests.factor c * value h < Erdos66PolynomialSpectralTests.factor c+τ := by
  let M := (Erdos66PolynomialSpectralTests.factor c+1)*(1+sqrt π)
  have dn : 0≤Erdos66PolynomialSpectralTests.factor c := by unfold Erdos66PolynomialSpectralTests.factor;positivity
  have mp : 0<M := by dsimp [M];positivity
  let δ := min (1/2:ℝ) (τ/(2*M))
  have dp : 0<δ := lt_min (by norm_num) (by positivity)
  have small : δ<1 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨l,h,br,lo,hi⟩ := sandwich dp small
  have close : δ*M≤τ/2 := by
    have := (le_div_iff₀ (by positivity : 0<2*M)).mp (min_le_right (1/2:ℝ) (τ/(2*M)))
    dsimp [δ];linarith
  have b : Erdos66PolynomialSpectralTests.factor c*(1+sqrt π)≤M := by dsimp [M];nlinarith only [sqrt_nonneg π]
  have err : δ*(Erdos66PolynomialSpectralTests.factor c*(1+sqrt π))<τ := (mul_le_mul_of_nonneg_left b dp.le).trans_lt (close.trans_lt (half_lt_self tp))
  refine ⟨l,h,br,?_,?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_left lo dn,err]
  · nlinarith only [mul_le_mul_of_nonneg_left hi dn,err]

theorem radial_real {A : Set ℕ} {c : ℝ}
    (law : Tendsto (fun n : ℕ => (sumRep A n:ℝ)/log n) atTop (𝓝 c)) (p : ℝ[X]) :
    Tendsto (fun N => (probe A N 1 p).re/sqrt (scale N)) atTop (𝓝 (Erdos66PolynomialSpectralTests.factor c * value p)) := by
  simpa only [Function.comp_def,Complex.div_ofReal_re,Complex.ofReal_re] using
    Complex.continuous_re.continuousAt.tendsto.comp (radial_polynomial law p)

theorem squeeze_bounds {A : Set ℕ} {c : ℝ}
    (law : Tendsto (fun n : ℕ => (sumRep A n:ℝ)/log n) atTop (𝓝 c)) {τ : ℝ} (tp : 0<τ) :
    ∃ l h : ℝ[X], (∀ u ∈ Set.Icc (0:ℝ) 1,
      u*l.eval u ≤ step (node 1) u ∧ step (node 1) u ≤ u*h.eval u) ∧
      ∀ᶠ N : ℕ in atTop, Erdos66PolynomialSpectralTests.factor c-τ < (probe A N 1 l).re/sqrt (scale N) ∧
        (probe A N 1 h).re/sqrt (scale N) < Erdos66PolynomialSpectralTests.factor c+τ := by
  obtain ⟨l,h,br,lo,hi⟩ := brackets c tp
  exact ⟨l,h,br,((radial_real law l).eventually_const_lt lo).and ((radial_real law h).eventually_lt_const hi)⟩

open scoped Classical in
noncomputable def count (A : Set ℕ) (N : ℕ) :=
  ((range (N+1)).filter (fun n => n∈A)).card

theorem count_eq (A : Set ℕ) (N : ℕ) : (count A N:ℝ)=(hard A N 1).re := by
  classical
  simp only [hard,Complex.re_sum,term,one_pow,apply_ite Complex.re,Complex.one_re,Complex.zero_re]
  rw [←sum_filter]
  simp [count]

theorem counting {A : Set ℕ} {c : ℝ}
    (law : Tendsto (fun n : ℕ => (sumRep A n:ℝ)/log n) atTop (𝓝 c)) :
    Tendsto (fun N => (count A N:ℝ)/sqrt (scale N)) atTop (𝓝 (Erdos66PolynomialSpectralTests.factor c)) := by
  apply Metric.tendsto_nhds.mpr
  intro τ tp
  obtain ⟨l,h,br,ev⟩ := squeeze_bounds law tp
  filter_upwards [ev,eventually_ge_atTop (1:ℕ)] with N e np
  obtain ⟨lo,hi,_⟩ := compare A np l h br (norm_one (α:=ℂ))
  have low := div_le_div_of_nonneg_right lo (sqrt_nonneg (scale N))
  have high := div_le_div_of_nonneg_right hi (sqrt_nonneg (scale N))
  rw [count_eq,Real.dist_eq,abs_lt]
  exact ⟨by linarith only [e.1,low],by linarith only [e.2,high]⟩

theorem cancellation {A : Set ℕ} {c : ℝ}
    (law : Tendsto (fun n : ℕ => (sumRep A n:ℝ)/log n) atTop (𝓝 c))
    {w : ℕ → ℂ} (unit : ∀ N, ‖w N‖=1)
    (far : Tendsto (fun N : ℕ => (N:ℝ)*‖1-w N‖) atTop atTop) :
    Tendsto (fun N => hard A N (w N)/(sqrt (scale N):ℝ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨l,h,br,ev⟩ := squeeze_bounds law (show 0<ε/4 by positivity)
  have nd := Metric.tendsto_nhds.mp (minor_polynomial law unit far l) (ε/4) (by positivity)
  filter_upwards [ev,nd,eventually_ge_atTop (1:ℕ)] with N e tiny np
  rw [dist_zero_right,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)] at tiny ⊢
  have d := (compare A np l h br (unit N)).2.2
  have tri := norm_sub_norm_le (hard A N (w N)) (probe A N (w N) l)
  have a := div_le_div_of_nonneg_right d (sqrt_nonneg (scale N))
  have b := div_le_div_of_nonneg_right tri (sqrt_nonneg (scale N))
  simp only [sub_div] at a b
  linarith only [a,b,e.1,e.2,tiny,ep]

end Erdos66HardCutoffProfile
