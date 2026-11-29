# Two exact limits for extreme signed Hardy moments

## Kernel replay

Lean 4.33.1 checked 61 modules in fresh kernel processes, including every new proof, the pinned DeepMind statement, fifteen Wiener dependency modules and both documented bridges. For 243 unchanged notebook modules, the check reused independent kernel receipts after matching their sources, compiled objects and transitive imports. The closure covers 286 notebook sources and 891 distinct axiom reports. Every report uses only a subset of `propext`, `Classical.choice` and `Quot.sound`.

Write \(y_h=S'(h,p)/p\) for an even interior numerator \(h\), and \(M_p(d)=\sum_h y_h|y_h|^d\) for \(d>0\). For every \(\varepsilon>0\) and all sufficiently small fixed \(d>0\), both intervals
\[
 \bigl|d^2 M_p(d)-1/\pi^2\bigr|<\varepsilon,
 \qquad
 \bigl|d^2 M_p(d)+1/\pi^2\bigr|<\varepsilon
\]
occur with positive limiting prime frequencies. Each frequency is the same in every fixed reduced class modulo a power of two, including \(p\equiv1\pmod8\). These frequencies can depend on \(d\) and \(\varepsilon\). The limit in the prime cutoff is taken with \(d\) fixed. [Canonical Hardy rows](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean) · [Original paper](https://doi.org/10.1007/s00025-025-02584-2)

## The two exceptional samples

For the profinite signed Hardy mark \(M_x(d)\), the exact limits at \(x=1,-1\) are
\[
 \lim_{d\downarrow0} d^2 M_1(d)=1/\pi^2,\qquad
 \lim_{d\downarrow0} d^2 M_{-1}(d)=-1/\pi^2.
\]
These are real-axis limits at two specified units. At Haar-almost every unit the Dirichlet profile has a simple pole at one. [Generic Laurent coefficient](HARDY-PROFILE-CONTINUATION.md) · [Exact exceptional coefficients](ThetaHardySpecialDoubleResidues.lean)

Put \(A(d)=\sum_{n\text{ odd},\,n>0}n^{-1-d}\). Extracting the greatest common divisor from odd pairs gives the exact mass \(P(d)=A(d)^2/A(1+2d)\) of the primitive pairs, with weight \((ub)^{-1-d}\). The increasing triangle \(u<b\) has positive sign at the identity and contributes \((P(d)-1)/2\). In the other triangle, for every odd \(b>1\), the signed primitive numerator has mean zero over its period \(2b\). Summation by parts bounds its tail from \(u=b\) by \(4b\,b^{-1-d}\) before applying the denominator weight. Including the row \(b=1\) gives
\[
 |M_1(d)-P(d)/2|\le5A(d)+1/2.
\]
Since \(dA(d)\to1/2\) and \(A(1+2d)\to\pi^2/8\), the lower triangle determines the quadratic coefficient. Reflection gives \(M_{-1}(d)=2A(d)-M_1(d)\). Continuity in the profinite unit puts positive Haar mass in each open band. The common dyadic prime law and the absence of atoms give the exact classwise frequencies.

The observable is a signed power of each normalized canonical row before summing over numerators. The prime frequencies concern this statistic. Gaiser supplies a hosted proof of the pinned degree-zero growth target, and Fraser gives a degree-zero asymptotic. The signed row powers here have positive degree. [Gaiser's proof and checker](https://github.com/lefttosolve2/open-math-agents/pull/84530) · [Fraser](https://zenodo.org/records/23935368) Liu and Zhang treat even power means of individual Hardy sums. Lägeler studies residue distributions of individual Hardy sums. The live duplicate review included the DeepMind target, the Left to Solve entries, Open Math Agents, and the notebook. [Liu–Zhang](https://ir.library.osaka-u.ac.jp/repo/ouka/all/10379/1658ojm.pdf) · [Lägeler](https://arxiv.org/abs/2207.04828) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/7589) · [OMA reduction](https://github.com/lefttosolve2/open-math-agents/pull/21388)

The following prime specialization uses the pinned fixed-progression prime number theorem. Codex assisted with the proof and formalization. [Arithmetic bridge](NATURAL-PRIME-MEAN.md) · [Wiener source](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/PrimeNumberTheoremAnd/Wiener.lean) · [Replay instructions](../../README.md)

```lean
import ThetaHardyQuadraticPrimeBands
import ThetaPNTCorollaries

/-! Positive ordinary-prime frequencies of the two sharp quadratic bands in each dyadic class. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyQuadraticBandsPNT
open ThetaHardyQuadraticPrimeBands ThetaHardySpecialDoubleResidues ThetaHardyDegreeFrequencies

theorem original {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∃ A B : ℝ,0<A ∧ 0<B ∧ ∀ {k r : ℕ},r.Coprime (2^k) → r<2^k →
      Tendsto (frequency (2^k) r d (band d constant ε)) atTop (𝓝 A) ∧
      Tendsto (frequency (2^k) r d (band d (-constant) ε)) atTop (𝓝 B) :=
  ThetaHardyQuadraticPrimeBands.original ThetaPNTCorollaries.progression_mangoldt hε

#print axioms original
end Arxiv.«2501.03234».ThetaHardyQuadraticBandsPNT
```
