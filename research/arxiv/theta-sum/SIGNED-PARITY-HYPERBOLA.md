# A signed parity obstruction on a hyperbola of indices

Write \(t=\lfloor\log_2p\rfloor\) and \(s=\lfloor\sqrt{t}/128\rfloor\). At level \(s\le i<t\), put \(J=2^i\), \(N=\min(\lfloor p/2\rfloor,2J)\), and \(T=J/[16384(i+1)]\). For each numerator index \(k<N\), start at \(a_k=\max(J,k+1)\). For \(1\le n\le N-a_k\), form the \(n\) least residues
\[
 \frac{2k+1}{2(a_k+j)+1}\pmod p,\qquad 0\le j<n .
\]
Let \(C_{i,k}\) count the endpoints \(n\) for which the number of **even** residues exceeds the number of odd residues by more than \(T\). The endpoint comparison can use integer arithmetic.

For every sufficiently large odd prime with \(S(p)\le p\log p/100\), the untruncated charge satisfies
\[
 \sum_{i=s}^{t-1}\frac1{2^i}\sum_{k<N}\frac{C_{i,k}}{k+1}>\frac{t}{1024}.
\]
The arithmetic sign and the starting point of each prefix are prescribed. In particular, an eventual upper bound \(t/1024\) for these nonnegative counts implies every fixed lower slope of the pinned Conjecture 4.4. [Signed count and exact implication](ThetaSignedParityObstruction.lean) · [Pinned conjectures](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean)

## Kernel replay

Independent Lean 4.33.1 replay checked 23 modules, including the 22 notebook sources and the pinned DeepMind source. All 124 distinct axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`.

## Truncation by the product of the two indices

Set \(B=2^{68}p(t+1)^5\) and retain just \(k<\lfloor B/J\rfloor+1\). The truncated charge is still greater than \(3t/4096\) at every such prime. Across all levels there are at most \(4Bt\) numerator–endpoint pairs before removing empty or short prefixes. Computing successive unweighted prefix differences therefore takes \(O(p(1+\log p)^6)\) quotient-parity evaluations once the modular inverses have been tabulated. The count concerns arithmetic evaluations. It gives no uniform upper bound for the retained charge. For fixed slope \(n\), an eventual upper bound \(3t/4096\) implies the exact upstream conclusion \(np<S(p)\) at sufficiently large odd primes. [Truncation, pair count and original-sum implication](ThetaParityHyperbola.lean)

## Why the sign and the cutoff survive

The lower cotangent triangle is at most \(-pt/256\) when the original sum is small. The absolute costs of its levels below \(s\) total at most \(pt/1024\). In each remaining column, each step changes the prefix sum by one. If \(C\) endpoints are below \(-T\), every prefix is bounded below by \(-T-C\). Abel summation against the positive decreasing cotangent weight gives
\[
 -\mathrm{tile}_i\le p/4096+\frac{2p}{J}\sum_{k<N}\frac{C_{i,k}}{k+1}.
\]
Summing this inequality retains the orientation of the original triangular contribution. [Path occupancy](ThetaNegativePrefixCount.lean) · [One-sided Abel estimate](ThetaNegativePrefixBlocks.lean) · [Earlier absolute-value reduction](RECIPROCAL-RESONANCE.md)

Extend the parity sign by zero at zero. For any distinct inverse residues \(D\subset\mathbb F_p\), its sum over \(d x\) satisfies
\[
 \sum_{x\bmod p}\left|\sum_{d\in D}\operatorname{parity}(d x)\right|^2
 \le4p\,|D|\,H_{\lfloor p/2\rfloor}^2 .
\]
Indeed the signed additive Fourier coefficients have zero constant term and total absolute mass at most \(2p H_{\lfloor p/2\rfloor}\). For every nonzero frequency, Parseval gives exactly \(p|D|\) for the complete numerator second moment. Weighted Cauchy–Schwarz gives the inequality. [Dilation Parseval](ThetaDilationMeanSquare.lean) · [Signed numerator estimate](ThetaParityNumeratorEnergy.lean)

If the difference of two prefixes falls below \(-T\), one of the two prefixes of the signed walk has magnitude greater than \(T/2\). Since the increments have magnitude at most one, summing squared prefixes costs more than \(T^3/64\). Summing this bound over the available numerators, then using the harmonic weight \(1/(k+1)\) on \(k\ge K\), bounds the discarded charge by \(1/4096\) per dyadic level at the stated cutoff. This uses the second moment over all numerators at the actual prime. [Cubic energy cost](ThetaPrefixSquareBudget.lean) · [All finite denominator prefixes](ThetaParityPrefixEnergy.lean) · [Arithmetic tail](ThetaNegativePrefixTail.lean)

The published problem asks for positivity at **every** odd prime. This criterion leaves the large-prime retained-count estimate and the finite initial range open. The active Hardy-sum reduction expresses the original quantity in terms of a different remainder. [Berndt, Bhat, Meyer, Xie and Zaharescu](https://arxiv.org/abs/2501.03234) · [DeepMind reduction](https://github.com/google-deepmind/formal-conjectures/issues/7589) · [LTS](https://lefttosolve.com/p/Arxiv.2501.03234.conjecture_1_1.R1.H2.R1.H1)

Codex assisted with the derivation and Lean formalization.
