# A small theta sum needs large numerators inside the separated cone

Put \(L=\log p\), \(Y=\lfloor\exp(\sqrt L/32)\rfloor\) and \(K=\lfloor\exp(L^{1/4})\rfloor\). If \(S(p)\le pL/100\) at a sufficiently large odd prime, the signed cotangent contribution from odd pairs
\[
        2K+1\le v,\qquad Yv<u<p
\]
is strictly less than \(-pL/4\). This applies to every sufficiently large prime \(1\bmod8\) satisfying the small-sum hypothesis. It removes a growing interval of numerator values from the earlier separated-pair obstruction. The sign of the remaining sum is open. [Lean statement](ThetaInteriorSignObstruction.lean) · [Separated-pair theorem](EXPONENTIALLY-SEPARATED-TRIANGLE.md) · [Original sum and pinned statements](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean) · [Berndt, Bhat, Meyer, Xie and Zaharescu](https://doi.org/10.1007/s00025-025-02584-2)

**Analytic input.** The Lean theorem takes \(\texttt{ThetaBourgainGaraev.InitialSumEstimate}\) as a hypothesis. This is the bound on ordinary initial reciprocal exponential sums for \(2\le N<p\), with nonzero multiplier, supplied by Bourgain and Garaev's Theorem 16. Their proof is external to this kernel replay. The finite column estimates and their transfer to the pinned integer \(S(p)\) are proved in Lean. [Bourgain–Garaev, Theorem 16](https://arxiv.org/pdf/1211.4184#page=10) · [Exact Lean hypothesis](ThetaBourgainGaraev.lean) · [Initial-sum normalization](ThetaReciprocalPrefixes.lean)

## Kernel replay

Independent Lean 4.33.1 replay checked 62 modules, including the 61 notebook sources and the pinned DeepMind source. All 205 distinct axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`.

## Uniform deletion range

Write \(R_Y(p)\) for the signed sum in \(Yv<u\). Let \(B_{Y,K}(p)\) be its part with \(v=2k+1,\ 0\le k<K\). For all sufficiently large odd primes and all integers \(Y\ge1,K\ge0\),
\[
 |B_{Y,K}(p)|\ll pH_{\min(K,\lfloor p/2\rfloor)} L^{2/3}(\log L)^{8/3}.
\]
In particular, every fixed \(\delta>0\) admits \(c>0\) such that \(\log K\le cL^{1/3}/(\log L)^{8/3}\), \(K\ge1\), implies \(|B_{Y,K}(p)|\le\delta pL\), uniformly in \(Y\). For \(\log K\le L^\beta\), any fixed \(\beta<1/3\) gives \(o(pL)\). Taking \(\delta=1/12\) leaves the stated negative mass. There is also a suitable fixed \(c>0\) for which an eventual lower bound \(-pL/4\) on the remaining contribution at \(K=\lfloor\exp(cL^{1/3}/(\log L)^{8/3})\rfloor\) implies every natural linear threshold in pinned Conjecture 4.4. [Numerator mass](ThetaSmallNumeratorMass.lean) · [Permitted heights](ThetaNumeratorHeightScale.lean) · [Deletion estimate](ThetaNumeratorPrefixDeletion.lean) · [Pinned growth implication](ThetaInteriorSignObstruction.lean)

## One clipped column

For any fixed numerator and any positive starting denominator index, divide the cotangent-weighted column by \(p\). Its absolute value is \(O(L^{2/3}(\log L)^{8/3})\). This bound is uniform in both indices. Transposing \(Yv<u\) produces just such a column. Summing its bound against the remaining cotangent weights costs at most \(pH_{\min(K,\lfloor p/2\rfloor)}\). [Column estimate](ThetaUniformNumeratorColumns.lean) · [Exact decomposition](ThetaSmallNumeratorMass.lean)

At dyadic denominator level \(i\), partial summation gives the smaller of \(2\) and \(4/t+B/((i+1)\sqrt{i+1})\), where \(t=\lfloor\log_2 p\rfloor\) and \(B=512(H_t+2)K_0\) for an initial exponential-sum bound with coefficient \(K_0\). Summing the first \(T\) blocks trivially and telescoping the later reciprocal-square-root increments costs at most \(2T+4+2B/\sqrt T\). Taking \(T=\lceil((H_t+2)K_0)^{2/3}\rceil\) gives the finite bound \(1032((H_t+2)K_0)^{2/3}\). Bourgain–Garaev supplies \(K_0\ll L(\log L)^3\). [Interval discrepancy](ThetaNumeratorColumnDiscrepancy.lean) · [Clipped blocks](ThetaNumeratorColumnBlock.lean) · [Dyadic tiling](ThetaNumeratorColumnTiling.lean) · [Telescoping tail](ThetaNumeratorSummableTail.lean) · [Finite bound](ThetaNumeratorColumnAggregate.lean) · [Choice of cutoff](ThetaNumeratorColumnScale.lean)

The notebook's earlier transfer gives a bound for the whole sum from the same external estimate. The Hardy-row and even-continued-fraction reductions have different remaining hypotheses. [Earlier whole-sum estimate](SHORT-RECIPROCAL-BOUND.md) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/7589) · [Continued-fraction reduction](https://github.com/lefttosolve2/open-math-agents/pull/21388)

Codex assisted with the derivation and Lean formalization.
