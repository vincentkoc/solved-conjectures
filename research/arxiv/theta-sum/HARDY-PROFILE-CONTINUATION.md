# A random Laurent coefficient for the prime theta residual

## Kernel replay

Lean 4.33.1 checked 34 modules in fresh kernel processes, including every new proof, the pinned DeepMind statement, fifteen Wiener dependency modules and both documented bridges. For 230 unchanged notebook modules, the check reused independent kernel receipts after matching their sources, compiled objects and transitive imports. The closure covers 246 notebook sources and 816 distinct axiom reports. Every report uses only a subset of `propext`, `Classical.choice` and `Quot.sound`.

Let \(S(p)\) be the integer double sum of Berndt, Bhat, Meyer, Xie and Zaharescu. Put \(R(p)=S(p)/p-\tfrac12\log p\), and let \(D\) be its limiting prime mean. For Haar-almost every profinite unit \(x\), the signed Hardy Dirichlet series \(F_x(s)\) extends meromorphically to \(\Re s>32/33\). It has exactly one pole there, at \(s=1\), of order one and residue \(1/2\). The distribution of its constant Laurent coefficient is the ordinary prime limiting distribution of
\[
 R(p)-D+\tfrac12(\gamma+\log 2).
\]
Subtracting the full odd zeta factor \((1-2^{-s})\zeta(s)\) instead gives a boundary value with the limiting law of \(R(p)-D\). The ordinary empirical measure weights each prime \(p\le X\) equally. [Original paper](https://doi.org/10.1007/s00025-025-02584-2) · [Canonical Lean source](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean) · [Prime mean](NATURAL-PRIME-MEAN.md)

## Continuation through the critical line

For \(s=1+d\), \(d>0\), the series specializes to the profinite limit of the signed row moment \(\sum_h y_h|y_h|^d\), with \(y_h=S'(h,p)/p\) on the even interior rows. Its coefficients sum the signs of primitive odd pairs \((u,b)\) with product \(n\). The centered cutoff \(P_N\) restricts to \(ub\le N\). Choosing the denominator cutoff near \(N^{16/33}\) in the reciprocal estimate gives \(\lVert P_N-Y\rVert_2\ll N^{-1/33}\), where \(Y\) represents the original centered residual. [Same-prime reconstruction](MELLIN-RECONSTRUCTION.md)

For \(z=s-1\), the analytic remainder is
\[
Y(x)+\sum_{n\ge1}\bigl(n^{-z}-(n+1)^{-z}\bigr)\bigl(P_n(x)-Y(x)\bigr).
\]
Summing the majorants at rational real parts gives one set of full Haar measure on which this series converges locally uniformly for \(\Re z>-1/33\). Summation by parts identifies it with the centered profile at each point of a countable sequence accumulating inside the original domain. The identity theorem gives agreement throughout \(\Re s>1\) for each sample in that set. Restoring the principal Dirichlet L-function modulo two gives the pole. The expansion of the zeta function at one gives the shift \((\gamma+\log 2)/2\).

The almost-everywhere qualification matters. At the units \(1,-1\), for \(0<d\le1/65536\), the real profiles satisfy \(F_1(1+d)\ge d^{-2}/5184\) and \(F_{-1}(1+d)\le-d^{-2}/10368\). The proof uses reciprocal pairing in each finite cutoff and reflection between the two units. The native Lean statement at generic samples includes `meromorphicOrderAt = (-1 : ℤ)`. The exponent 32/33 comes from the cutoff estimate. The positive-degree profile uses the canonical rows. Matt Gaiser's hosted OMA proof covers the pinned eventual growth statement at degree zero, and Fraser gives a degree-zero asymptotic. [Profile continuation and prime law](ThetaHardyPrimeBoundaryLaw.lean) · [Exceptional samples](ThetaHardyExceptionalProfiles.lean)

Berndt and Goldberg derive reciprocity and transformation formulas for classical Hardy sums. Lägeler treats the distribution of their individual integer values modulo fixed integers. The random object here is the Dirichlet series of signed row aggregates associated to the prime theta sum. Live checks covered the DeepMind target and issue, Left to Solve, Open Math Agents, and the notebook. [Berndt–Goldberg](https://doi.org/10.1137/0515011) · [Lägeler](https://arxiv.org/abs/2207.04828) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/7589) · [Gaiser's hosted proof](https://github.com/lefttosolve2/open-math-agents/pull/84530) · [Fraser](https://zenodo.org/records/23935368) · [OMA reduction](https://github.com/lefttosolve2/open-math-agents/pull/21388)

The following ordinary-prime specialization uses the independently replayed fixed-progression prime number theorem. Codex assisted with the proof and formalization. [Wiener source](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/PrimeNumberTheoremAnd/Wiener.lean) · [Replay instructions](../../README.md)

```lean
import ThetaHardyPrimeBoundaryLaw
import ThetaPNTCorollaries

/-! Ordinary prime limits for the random Laurent coefficient, with the pinned arithmetic theorem. -/
noncomputable section
open Filter Topology MeasureTheory
namespace Arxiv.«2501.03234».ThetaHardyPrimeBoundaryPNT
open ThetaHardyPrimeBoundaryLaw ThetaHardyLaurentCoefficient ThetaPrimeLaw ThetaHardyEndpointDenominators
open ThetaHardyEndpointIdentification

theorem original : Tendsto (empirical statistic) atTop (𝓝 (haarLaw (asL1 endpoint))) :=
  ThetaHardyPrimeBoundaryLaw.original ThetaPNTCorollaries.progression_mangoldt

theorem laurent : Tendsto (empirical (fun p => statistic p+ThetaHardyLaurentCoefficient.shift)) atTop
    (𝓝 ((haarLaw (asL1 endpoint)).map translation_cont.measurable.aemeasurable)) :=
  laurent_law ThetaPNTCorollaries.progression_mangoldt

#print axioms original
#print axioms laurent
end Arxiv.«2501.03234».ThetaHardyPrimeBoundaryPNT
```
