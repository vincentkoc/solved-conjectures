# Mean square reconstruction of the original theta sum by signed Hardy powers

## Kernel replay

Lean 4.33.1 checked 33 modules in fresh kernel processes, including every new proof, the pinned DeepMind statement, fifteen Wiener dependency modules and both documented bridges. For 217 unchanged notebook modules, the check reused independent kernel receipts after matching their sources, compiled objects and transitive imports. The closure covers 232 notebook sources and 777 distinct axiom reports. Every report uses only a subset of `propext`, `Classical.choice` and `Quot.sound`.

For \(x_h=S'(h,p)/p\), set \(M_p(d)=\sum_{1\le h<p,\ h\ {\rm even}}x_h|x_h|^d\). Write \(D\) for the limiting prime mean of \(S(p)/p-\tfrac12\log p\) and \(A(d)=\sum_{n\ {\rm odd},\,n\ge1}n^{-(1+d)}\). Use the same prime in the predictor and the target:
\[
  E_d(p)=\frac{S(p)}p-\left(\frac12\log p+D+M_p(d)-A(d)\right).
\]
There is an absolute \(C>0\) such that, for **every** \(d>0\), the ordinary prime mean of \(E_d(p)^2\) has a limit in \([0,Cd^2]\). In each fixed reduced class \(a\bmod q\), the limit with the class's own prime count as denominator belongs to \([0,\varphi(q)Cd^2]\). Thus the root mean square discrepancy is \(O(d)\) as \(d\downarrow0\) after the prime limit. The results quantify the order of limits. [Canonical prediction](ThetaHardyCanonicalPrediction.lean) · [Global and class limits](ThetaHardyMellinPrimeEndpoint.lean) · [Definition and mean of the original residual](PRIME-RESIDUAL-LAW.md) · [Hardy power means](SIGNED-POWER-PRIME-LAWS.md)

## The common reciprocal rows

On the profinite unit group with normalized Haar measure, let \(F_d\) denote the signed power mark. Its denominator-one terms sum to \(A(d)\). For denominator \(b\ge2\), let \(R_{b,K}\) be the cylinder taking the first \(K\) primitive signed reciprocal numerators. The Haar inner product of \(R_{b,K}/b\) and \(R_{c,J}/c\) in absolute value is exactly the previously bounded finite residue covariance kernel. The passage to the unit residues costs \(\operatorname{lcm}(b,c)/\varphi(\operatorname{lcm}(b,c))\); the row product vanishes off the units. The weighted kernel sum bounds the \(L^2\) norm of all denominators beyond \(U\) by \(O(U^{-1/16})\), uniformly in the numerator windows. For fixed \(b\), reflection across one period gives a bounded prefix of its unweighted signs. Partial summation then bounds the cost of all numerators after \(K\) in the undivided row by \(4b/(K+1)\). [Gram matrix](ThetaHardyEndpointRows.lean) · [Numerator error](ThetaHardyEndpointNumerators.lean) · [Denominator tail](ThetaHardyEndpointDenominators.lean)

Let \(P_N=\sum_{2\le b\le N}R_{b,\lfloor N/b\rfloor}/b\). The full-row limit \(Y\) satisfies, for \(1\le U\le N\),
\[
 \|P_N-Y\|_2\le C_0 U^{-1/16}+4U^2/N .
\]
The finite periodic models for the original residual use these same rows, with a common-factor weight tending to \(\pi^2/8\) at each fixed denominator. Its factor \(8/\pi^2\) in the arithmetic model cancels exactly. Consequently \(Y\) represents \(S(p)/p-\tfrac12\log p-D\) on the primes. This identifies the endpoint on the same probability space as every \(F_d\). [Hyperbolic cutoff bound](ThetaHardyHyperbolicEndpoint.lean) · [Arithmetic identification](ThetaHardyEndpointIdentification.lean)

## The linear rate at the boundary

Weighting the increments \(P_j-P_{j-1}\) by \(j^{-d}\) recovers \(F_d-A(d)\) in \(L^2\). The triangular sum over products \(ub\le N\) gives the exact finite identity. Write \(\beta=2^{48}\). On a block \(\beta^k\le j<\beta^{k+1}\), the cutoff estimate with \(U=2^{16k}\) gives \(\|P_j-Y\|_2\le C_1 2^{-k}\). Partial summation weights these errors with \(j^{-d}-(j+1)^{-d}\), which are nonnegative and telescope on each block to at most \(1-\beta^{-d}\le d\log\beta\). Summing the geometric errors proves
\[
 \|F_d-A(d)-Y\|_2\le C_2 d.
\]
[Product layers](ThetaHardyEndpointTriangles.lean) · [Weighted limit](ThetaHardyEndpointWeights.lean) · [Block estimate](ThetaHardyEndpointBlocks.lean) · [Linear error](ThetaHardyMellinRate.lean)

The ordinary prime and Haar discrepancies have common periodic approximations. For each fixed \(d\), \(M_p(d)\) is bounded on the primes, and the original residual has bounded empirical fourth moment. Truncation therefore transfers the square of the paired discrepancy, with limit exactly \(\|F_d-A(d)-Y\|_2^2\). Masking the same error by a reduced residue class and dividing by its prime density gives the conditional second moment. [Paired approximations](ThetaHardyEndpointPaired.lean) · [Fourth moment control](ThetaHardyEndpointFourth.lean) · [Square transfer](ThetaHardyEndpointPrimeSquares.lean)

## Source comparison

The prediction uses the signed integer sum \(S\) and its \(S'\) rows from the pinned statement. At \(d=0\) the finite moment is \(S(p)/p\); for \(d>0\) its centering \(A(d)\) grows like \(1/(2d)\) as \(d\downarrow0\). Matt Gaiser’s hosted Open Math Agents proof establishes the pinned lower-growth statement at degree zero. Fraser obtains the leading asymptotic for that linear sum. The estimate here controls the limiting mean square of the positive-degree predictor evaluated at the same prime. [Gaiser](https://github.com/lefttosolve2/open-math-agents/pull/84530) · [Fraser](https://zenodo.org/records/23935368) Liu and Zhang study even powers at a fixed denominator, Zhang studies averages over short numerator intervals, and Lägeler studies individual Hardy sums. Checks of DeepMind, OMA, Left to Solve and the personal notebook yielded no matching paired endpoint estimate. [DeepMind statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean) · [Original paper](https://doi.org/10.1007/s00025-025-02584-2) · [Liu and Zhang](https://ir.library.osaka-u.ac.jp/repo/ouka/all/10379/1658ojm.pdf) · [Zhang](https://www.cambridge.org/core/journals/proceedings-of-the-royal-society-of-edinburgh-section-a-mathematics/article/abs/mean-value-of-hardy-sums-over-short-intervals/6E85AA547E32AF3912B33C4DD812F5A4) · [Lägeler](https://arxiv.org/abs/2207.04828) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/7589) · [OMA H3](https://github.com/lefttosolve2/open-math-agents/pull/21388)

The following declaration uses the fixed-progression prime number theorem from the pinned Wiener source. Codex assisted with the proof and formalization. [Arithmetic bridge](NATURAL-PRIME-MEAN.md) · [Wiener source](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/PrimeNumberTheoremAnd/Wiener.lean) · [Replay instructions](../../README.md)

```lean
import ThetaHardyCanonicalPrediction
import ThetaPNTCorollaries

/-! Unconditional reconstruction in ordinary prime mean square and in every fixed reduced class. -/
noncomputable section
open Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyMellinEndpointPNT
open ThetaHardyCanonicalPrediction ThetaCharacterPrimeMeans ThetaDyadicLaw ThetaNaturalPrimeMeans

theorem original : ∃ C : ℝ, 0 < C ∧ ∀ (d : ℝ), 0 < d →
    (∃ V : ℝ, 0 ≤ V ∧ V ≤ C*d^2 ∧ Tendsto (primeMean (fun p => ((S p:ℝ)/p-prediction d p)^2)) atTop (𝓝 V)) ∧
      ∀ {q a : ℕ}, 0 < q → a < q → a.Coprime q →
        ∃ V : ℝ, 0 ≤ V ∧ V ≤ q.totient*(C*d^2) ∧
          Tendsto (progressionMean q a (fun p => ((S p:ℝ)/p-prediction d p)^2)) atTop (𝓝 V) :=
  reconstructed ThetaPNTCorollaries.progression_mangoldt

#print axioms original
end Arxiv.«2501.03234».ThetaHardyMellinEndpointPNT
```
