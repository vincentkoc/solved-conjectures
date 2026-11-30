# Recovering the theta residual from extreme original rows at the same prime

## Kernel replay

Lean 4.33.1 checked 23 modules in fresh kernel processes, including every new proof and the pinned DeepMind statement. For 154 unchanged notebook modules, independent kernel receipts matched their source bytes, compiled objects, and transitive imports. The closure covers 176 notebook sources and 529 distinct axiom reports. All reports use only a subset of `propext`, `Classical.choice`, and `Quot.sound`.

Put \(H(p)=1+\lfloor\log_2\lfloor\log_2p\rfloor\rfloor\). For every odd prime \(p\), let \(U_p\) be the signed sum of the canonical even rows \(S'(h,p)\) satisfying
\[
 |S'(h,p)|>\frac{2p}{2H(p)+1}.
\]
Write \(d\) for the second-order constant of the divisible diagonal and \(c=d-(\gamma+\log2)/2\). The contribution of the complementary rows satisfies
\[
 \lim_{X\to\infty}\frac1{\pi(X)}
 \sum_{p\le X\ {\rm prime}}
 \left(\frac{S(p)-U_p}{p}-\frac12\log\frac{p}{H(p)}-c\right)^2=0.
\]
In particular, for each fixed \(\varepsilon>0\) the fraction of primes at which the absolute error in the parentheses exceeds or equals \(\varepsilon\) tends to zero. This approximates the original fluctuations \(S(p)/p-\frac12\log p\) by the same-prime statistic \(U_p/p-\frac12\log H(p)+c\). The bound is an ordinary-prime mean square estimate. [Prime mean square and exceptional fraction](ThetaHardySparseOriginalSum.lean) · [Diagonal constant](ThetaDiagonalConstant.lean) · [Pinned canonical sum and rows](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean)

Along all primes, the number of selected rows divided by \(H(p)(1+\log H(p))\) tends to \(2/\pi^2\). For large primes the selected indices are exactly the injective images of the positive odd coprime pairs \(u,b\) with \(ub\le H(p)\). An individual Hardy row may still cost more to evaluate than its index costs to identify. [Row count](ThetaHardySparseRowCount.lean) · [Exact set and signed approximation at the moving height](ThetaHardySparseSeparation.lean) · [Primitive pair count](ThetaPrimitiveHyperbolaAsymptotic.lean)

## The moving cutoff in prime mean square

For \(4^k\le X<4^{k+1}\), split the primes at \(2^k\). Above the split there are at most three possible values of \(H(p)\), regardless of \(k\). Apply the prime sieve to each admissible cutoff with denominators \(d>T\). Below the split the elementary polynomial bound in \(k\), times \(2^k\), is \(o(\pi(4^k))\). As a result, for each \(T\ge1\), the ordinary prime mean of the squared moving denominator tail is eventually at most \(C T^{-1/8}\), with the same \(C\) for all \(T\). [Three possible cutoffs](ThetaHardyDoubleLogCutoff.lean) · [Finite sieve](ThetaHardySparseCutoffSieve.lean) · [Ordinary prime tail estimate](ThetaHardySparsePrimeTail.lean)

For fixed \(T\), both the hyperbolic truncation and the finite cone model converge uniformly on the residue classes modulo \(T!\) to the same low-denominator rows. The finite cone already approximates the off-diagonal in prime mean square. For the original signed subtotal the deterministic Farey error divided by \(p\) is \(O(H(p)^2/p)\); its axis contributes \((\log H(p)+\gamma+\log2)/2+o(1)\). Combining the two approximations before taking the prime limit yields the displayed same-prime identity in mean square. [Uniform finite rows](ThetaHardySparseLowRows.lean) · [Off-diagonal comparison](ThetaHardySparseOffDiagonal.lean) · [Canonical transfer](ThetaHardySparseReconstruction.lean)

Fraser gives the pointwise leading asymptotic for the full sum, and Matt Gaiser’s OMA proof gives its eventual lower bound. The same-prime reconstruction here resolves the centered order-one term using a prescribed sparse set of original rows. [Fraser](https://zenodo.org/records/23935368) · [Gaiser’s OMA proof](https://github.com/lefttosolve2/open-math-agents/pull/84530)

Liu and Zhang treat moments of an individual Hardy sum across its numerators. Lägeler studies Hardy sums on rational arguments through continued fractions. Here the observable is a signed subtotal at one prime denominator selected by a moving absolute cutoff. The earlier notebook endpoint identifies a reciprocal model for the residual in a Hilbert space. The present estimate uses a single specified cutoff depending on the sampled prime, and evaluates the actual original rows. Codex assisted with the formalization. [Liu and Zhang](https://www.i-repository.net/contents/osakacu/sugaku/111F0000002-04104-1.pdf) · [Lägeler](https://doi.org/10.1007/s12188-024-00283-3) · [Earlier endpoint](ThetaHardyEndpointIdentification.lean) · [Original paper](https://doi.org/10.1007/s00025-025-02584-2) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/7589) · [OMA harmonic block](https://github.com/lefttosolve2/open-math-agents/pull/6519) · [Left to Solve](https://lefttosolve.com/api/solved)
