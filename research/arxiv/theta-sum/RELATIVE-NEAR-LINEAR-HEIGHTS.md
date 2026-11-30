# Positive signed theta mass up to a moving near-linear height

## Kernel replay

Lean 4.33.1 checked 12 modules in fresh kernel processes, including every new proof and the pinned DeepMind statement. For 207 unchanged notebook modules, independent kernel receipts matched their source bytes, compiled objects, and transitive imports. The closure covers 218 notebook sources and 555 distinct axiom reports. All reports use only a subset of `propext`, `Classical.choice`, and `Quot.sound`.

Let \(U_p(y)\) sum the original integer rows \(S'(h,p)\) over even \(1\le h<p\) with \(|S'(h,p)|>y\). Fix \(a>0\), and let \(A(p)\) tend to infinity in relative density among primes. For every \(\varepsilon>0\), the fraction of primes \(p\le X\) with
\[
   \left|\frac{U_p(y)}{p\log(p/y)}-\frac12\right|\ge\varepsilon
   \quad\text{for some }y\ge a\sqrt p,\quad p/y\ge A(p)
\]
tends to zero as \(X\to\infty\). Its denominator is \(\pi(X)\). In particular, outside a set of relative prime density zero, \(U_p(y)>\tfrac14p\log(p/y)>0\) simultaneously over this entire range. The endpoint and the height can depend on the prime. [Uniform theorem and sign](ThetaHardyEscapingHeight.lean) · [Signed canonical rows](ThetaHardySignedTailApproximation.lean)

For instance, \(y=p/\log\log p\) gives a signed subtotal asymptotic to \(\tfrac12p\log\log\log p\) in prime density. The relative estimate applies for arbitrarily slow growth of \(p/y\). The preceding uniform theorem had additive error \(o(p\log p)\), which can exceed the main term in this range. For arbitrary \(A(p)\) the exceptional set has relative prime density zero. The finite estimate below records the dependence on the starting scale. [Moving-height limit](ThetaHardyRelativeHeightLaw.lean) · [Earlier additive result](UNIFORM-LOG-HEIGHT-SPECTRUM.md)

## A finite estimate for the exceptional primes

Write \(W(H,p)\) for the reciprocal charge after removing its odd harmonic axis. For fixed \(B,\varepsilon>0\), there is \(C>0\) such that for every integer \(J\ge1\) one can choose \(L\) with
\[
 \frac{\#\{p\le X:\ \exists L\le H\le B\sqrt p,\
       |W(H,p)|\ge\varepsilon(1+\log H)\}}{\pi(X)}
 \le C\left(\frac1J+\frac1{1+\lfloor\log_4 X\rfloor}\right)
\]
for all sufficiently large \(X\). Here and above \(p\) runs over primes. Taking \(J\) large and then using density growth of the lower cutoff gives the moving estimate. [Cumulative count](ThetaHardyRelativeCutoffCount.lean) · [Prime-normalized transfer](ThetaHardyRelativeMovingCutoff.lean)

For the prime sample up to \(4^{k+1}\) above the sieve level, weight the second moment at dyadic scale \(2^j\) by \((1+j)^{-2}\). Summing from \(j=J\) costs at most \(1/J\) in the sieve term. The quadratic finite-period endpoint costs \(O(4^k/(1+k)^2)\). A fixed relative mesh interpolates each remaining cutoff \(H\) with error measured against \(1+\log H\). Chebyshev's inequality and the elementary lower bound for the prime count give the displayed fraction. [Two dyadic sums](ThetaHardyRelativeMeshWeights.lean) · [Weighted prime energy](ThetaHardyRelativeMeshEnergy.lean) · [Mesh exceptions](ThetaHardyRelativeMeshExceptions.lean) · [Interpolation](ThetaHardyRelativeMeshTransfer.lean)

With \(H=\lfloor p/y\rfloor\), the axis of the reciprocal model contributes \(\tfrac12\log H+O(1)\). When \(y/\sqrt p\) grows, the deterministic Farey transfer has error \(o(p(1+\log H))\). When that ratio stays bounded above and away from zero the square-root height theorem gives the same relative coefficient. The prime-density statement for arbitrary moving heights follows by refinement and by selecting a violating height. [Relative harmonic charge](ThetaHardyRelativeCharge.lean) · [Deterministic signed Farey transfer](ThetaHardyPowerHeightSignedTransfer.lean) · [Square-root balance](SIGNED-SQUARE-ROOT-SPLIT.md)

Lägeler studies the distribution of individual Hardy sums over rational arguments. The present aggregate is selected by the absolute size of the canonical row at the same prime denominator. For the full sum, Fraser gives a pointwise asymptotic with leading term \(\tfrac12p\log p\). Matt Gaiser's OMA proof supplies an eventual lower bound for the canonical full sum. The estimates above resolve its signed contribution from rows selected by a moving height. The formalization was assisted by Codex. [Fraser](https://zenodo.org/records/23935368) · [Gaiser’s OMA proof](https://github.com/lefttosolve2/open-math-agents/pull/84530) · [Lägeler](https://link.springer.com/article/10.1007/s12188-024-00283-3) · [Original theta paper](https://doi.org/10.1007/s00025-025-02584-2) · [Pinned DeepMind definitions](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/7589) · [OMA harmonic block](https://github.com/lefttosolve2/open-math-agents/pull/6519) · [Left to Solve](https://lefttosolve.com/api/solved)
