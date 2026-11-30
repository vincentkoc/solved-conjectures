# A one-third bound for the Dirichlet divisor error

For the pinned real function
\[
 \Delta(x)=\sum_{n=1}^{\lfloor x\rfloor}\tau(n)
       -x\log x-(2\gamma-1)x,
\]
the smoothing argument proves \(\Delta(x)=O(x^{1/3}(1+\log x)^2)\) from a single truncation estimate with error \(O(x^{1/3})\). In particular it gives \(O_\varepsilon(x^{1/3+\varepsilon})\) for each \(\varepsilon>0\). The remaining gap to the canonical open declaration is from \(1/3\) to \(1/4\). The exponent \(1/3\) is classical. Voronoï obtained a one-logarithm bound in 1903, and the estimate of Li and Yang is stronger. [Pinned declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/DirichletDivisorProblem.lean) · [Voronoï](https://doi.org/10.1515/crll.1903.126.241) · [Li and Yang](https://arxiv.org/abs/2308.14859)

## The smoothing estimate

Write \(t=\sqrt{x}\) and \(P(t)=\sum_{1\le n\le t}\tau(n)n^{-3/4}\cos(4\pi\sqrt n\,t-\pi/4)\). For \(1\le a<b\),
\[
 \left|\int_a^b P(t)\,dt\right|
 \le \sqrt{b-a}\,(1+\log\lfloor b\rfloor)^2.
\]
Each mode is present on \([\max(a,n),b]\) for \(n\le b\). Its integral is at most \(b-a\) in absolute value and at most \(1/\sqrt{n}\) by the sine antiderivative. Taking the geometric mean leaves the factor \((b-a)^{1/2}n^{-1/4}\). The remaining coefficient sum is at most \(\sum_{n\le b}\tau(n)/n\le(\sum_{j\le b}1/j)^2\), by writing \(n=jk\). This estimate accommodates every jump of the truncation at an integer. [Mode estimate](DivisorErrorVoronoiShortWaves.lean) · [Moving cutoff](DivisorErrorVoronoiMovingCutoff.lean) · [Harmonic mass](DivisorErrorVoronoiHarmonicMass.lean) · [Interval bound](DivisorErrorVoronoiShortAverage.lean)

Use intervals \([t-h,t]\) and \([t,t+h]\) with \(h=t^{-1/3}\). The integral gives a sample with a lower bound for \(P\) on the left and one with an upper bound on the right. The monotonicity of \(\sum_{n\le x}\tau(n)\) transfers these samples to \(\Delta(t^2)\) at a cost \(O(th\log t)\). The oscillatory part costs \(O(\sqrt{t/h}\,(1+\log t)^2)\). Both power factors are \(t^{2/3}\). [Samples](DivisorErrorVoronoiSamples.lean) · [Monotone transfer](DivisorErrorMonotoneVariation.lean) · [Pointwise comparison](DivisorErrorVoronoiAtSquare.lean)

## Prior formal work

The Hardy obstruction and Dirichlet square-root upper estimate already have accepted formal proofs. The open divisor problem has a reduction to a Voronoï truncation and an estimate for the unsmoothed cosine sum. Here the truncation alone supplies the analytic input. Absolute summation of its coefficients gives the exponent \(3/8+\varepsilon\). Integrating the same truncation on two short intervals reaches \(1/3+\varepsilon\). [Hardy proof](https://github.com/lefttosolve2/open-math-agents/pull/2896) · [Dirichlet proof](https://github.com/lefttosolve2/open-math-agents/pull/408) · [Canonical reduction](https://github.com/lefttosolve2/open-math-agents/pull/9236) · [Truncation reduction](https://github.com/lefttosolve2/open-math-agents/pull/53164)

## Replaying the truncation input

The pointwise theorem uses the reduction's absolute error bound of 12 between the canonical divisor error and its centered sawtooth sum. In the Voronoï truncation take `ε = 1/12`. This gives the fixed exponent (1/3) required by the smoothing proof. The three accepted components prove the contour shift, functional equation and stationary-phase estimates. The source used here is tharunekam's single-file assembly of those results, at commit `cb84ff6f82683616b141a826a152a440435db11e`. Its pull request was open when checked. Its exact source and the exact reduction were independently rebuilt on the notebook pin and replayed by the kernel. [Contour shift](https://github.com/lefttosolve2/open-math-agents/pull/62834) · [Functional equation](https://github.com/lefttosolve2/open-math-agents/pull/61548) · [Stationary phase](https://github.com/lefttosolve2/open-math-agents/pull/60802) · [Combined source](https://github.com/lefttosolve2/open-math-agents/blob/cb84ff6f82683616b141a826a152a440435db11e/proofs/DirichletDivisorProblem.dirichlet_divisor_problem.R1.H1.lean)

Compile the [reduction source](https://github.com/lefttosolve2/open-math-agents/blob/90053321923d27add52df938df45c4f731188107/reductions/DirichletDivisorProblem.dirichlet_divisor_problem.R1.lean) as `OMAReductions.R_DirichletDivisorProblem_dirichlet_divisor_problem_R1` and the combined source as `DirichletVoronoiRemainderOMA`. Their SHA-256 digests are `3ea9d728544ad291db1220da00ec4e3f4ef65352dca92880dfdf4139f2f258c2` and `6dd97dd40c5fe997d5a81a3df04842d5271479e94f886c23eaf64b3412194d1f`, respectively. With both source trees and all notebook modules in the Lean environment, compile the following as `DivisorErrorVoronoiRemainderComparison` and `DivisorErrorVoronoiOrdinary`. Each displayed axiom report contains only `propext`, `Classical.choice` and `Quot.sound`.

```lean
import DivisorErrorVoronoiUpperBound
import OMAReductions.R_DirichletDivisorProblem_dirichlet_divisor_problem_R1
/-! Comparison with the published truncation in OMA's divisor-problem reduction. -/
noncomputable section
open Filter Asymptotics Finset Real
namespace DirichletDivisorProblem.VoronoiComparison
open VoronoiSmoothing

theorem phase_sum (x : ℝ) : polynomial (sqrt x) =
    ∑ n ∈ Icc 1 ⌊sqrt x⌋₊,((n.divisors.card:ℝ)/(n:ℝ)^(3/4:ℝ))*
      cos (4*π*sqrt ((n:ℝ)*x)-π/4) := by
  unfold polynomial
  apply sum_congr rfl
  intro n _
  unfold coeff mode frequency
  rw [sqrt_mul (Nat.cast_nonneg n)]
  ring_nf

theorem fixed (h : OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R1.H1) :
    FixedApproximation := by
  obtain ⟨C,cp,H⟩ := (h (1/12) (by norm_num)).exists_pos
  unfold FixedApproximation
  apply isBigO_iff.mpr
  refine ⟨C+12,?_⟩
  filter_upwards [H.bound,eventually_ge_atTop (4:ℝ)] with x V hx
  let P := x^(1/4:ℝ)/(π*sqrt 2)*polynomial (sqrt x)
  let F := ∑ k ∈ Icc 1 ⌊sqrt x⌋₊,(Int.fract (x/(k:ℝ))-1/2)
  have xp : 0 < x := by linarith
  have pos := rpow_nonneg xp.le (1/3:ℝ)
  have A : |(-2)*F-P| ≤ C*x^(1/3:ℝ) := by
    dsimp only [P]
    rw [phase_sum]
    simpa only [F,show (1/4:ℝ)+1/12=1/3 by norm_num,Real.norm_eq_abs,abs_of_nonneg pos] using V
  have B := OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R1.divisorError_add_two_sawtooth_bound hx
  change |divisorError x+2*F| ≤ 12 at B
  simp only [Real.norm_eq_abs,abs_of_nonneg pos]
  change |divisorError x-P| ≤ (C+12)*x^(1/3:ℝ)
  rw [show divisorError x-P=(divisorError x+2*F)+((-2)*F-P) by ring]
  apply (abs_add_le ..).trans
  have one := one_le_rpow (show 1 ≤ x by linarith) (by norm_num : (0:ℝ) ≤ 1/3)
  linarith only [A,B,one]

#print axioms DirichletDivisorProblem.VoronoiComparison.phase_sum
#print axioms DirichletDivisorProblem.VoronoiComparison.fixed
end DirichletDivisorProblem.VoronoiComparison
```

```lean
import DivisorErrorVoronoiRemainderComparison
import DirichletVoronoiRemainderOMA
/-! The classical one-third upper exponent in the pinned real divisor error. -/
noncomputable section
open Filter Asymptotics Real
namespace DirichletDivisorProblem.VoronoiOrdinary

theorem approximation : VoronoiSmoothing.FixedApproximation := VoronoiComparison.fixed OMA.solution

theorem log_bound : divisorError =O[atTop] fun x => x^(1/3:ℝ)*((1+log x)^2+1) :=
  VoronoiSmoothing.log_bound approximation

theorem one_third : ∀ ε > (0:ℝ), divisorError =O[atTop] fun x => x^((1:ℝ)/3+ε) :=
  VoronoiSmoothing.one_third approximation

#print axioms OMA.solution
#print axioms DirichletDivisorProblem.VoronoiOrdinary.approximation
#print axioms DirichletDivisorProblem.VoronoiOrdinary.log_bound
#print axioms DirichletDivisorProblem.VoronoiOrdinary.one_third
end DirichletDivisorProblem.VoronoiOrdinary
```
