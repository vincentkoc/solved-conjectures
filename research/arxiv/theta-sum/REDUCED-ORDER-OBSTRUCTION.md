# Large multiplicative orders in a reduced theta pair

Write \(L=\log p\), and define the four integer cutoffs
\[
 Y=\lfloor e^{\sqrt L/32}\rfloor,\quad
 U=\lfloor e^{\sqrt L/8192}\rfloor,\quad
 V=\lfloor e^{L^{1/4}}\rfloor,\quad
 G=\lceil1024(1+L)\rceil.
\]
Consider the cotangent sum over odd \(u,v<p\) with \(Yv<u\). Keep a term if \(g=\gcd(u,v)\le G\), some prime \(q\mid u\) has \(\operatorname{ord}_q(p)>U\), and some prime \(r\mid v\) has \(\operatorname{ord}_r(p)>V\). Each term has its original signed weight \(2\cot(\pi u/(2p))\cot(\pi v/(2p))\,s_p(u,v)/p\), where \(s_p(u,v)\) is positive exactly when the least residue of \(vp^{-1}\pmod u\) is odd. Denote the resulting sum by \(E(p)\). For sufficiently large \(p\), the required primes can be chosen **distinct and dividing \(u/g\) and \(v/g\)** respectively. [Signed cells](ThetaCoordinateRestriction.lean) · [Exact order test](ThetaOrderSupport.lean) · [Reduced factors](ThetaReducedOrderFactors.lean)

Under the initial reciprocal-sum estimate in Bourgain and Garaev's Theorem 16, every sufficiently large odd prime satisfies
\[
 S(p)\le p\log p/100\quad\Longrightarrow\quad E(p)<-p\log p/4 .
\]
Hence an eventual lower bound \(E(p)\ge-p\log p/4\) implies every fixed linear lower bound in the pinned Conjecture 4.4. The Lean declarations take the published analytic estimate as an explicit hypothesis. The remaining signed bound on \(E(p)\) is open. [Original-sum implication, factors and growth](ThetaReducedOrderObstruction.lean) · [Pinned DeepMind statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean) · [Theta paper](https://doi.org/10.1007/s00025-025-02584-2) · [Bourgain–Garaev, Theorem 16](https://arxiv.org/pdf/1211.4184#page=10)

## Kernel replay

Independent Lean 4.33.1 replay checked 79 modules, including the 78 notebook sources and the pinned DeepMind source. All 245 distinct axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`.

## The cost of the two prime restrictions

For a prime set \(P\) let \(M(P)=\prod_{q\in P}q^{\lfloor\log_q p\rfloor}\). An integer below \(p\) with every prime factor in \(P\) divides \(M(P)\). Put \(D(M)=\sum_{d\mid M}1/d\), \(J(M)=\sum_{d\mid M}(1+\log d)/d\). If \(B\) bounds the normalized signed column sums, deleting numerator indices supported on \(Q\), then denominator indices supported on \(P\), costs at most
\[
 2pB D(M(Q))+2pJ(M(P)).
\]
The order of deletion matters. Cancellation bounds each full clipped column in the first step. An absolute row estimate in the second step holds for every surviving set of columns. The finite inequality takes any such \(B\). [Finite joint deletion](ThetaTwoCoordinateRemoval.lean) · [Masked row bound](ThetaMaskedRowCost.lean) · [Column estimate](LARGE-NUMERATOR-OBSTRUCTION.md)

The bad primes of order at most \(h\) divide some \(p^d-1\) with \(1\le d\le h\). At most \(2h^2L\) primes occur in this union. Divisor estimates give \(D(M)=O(\log y)\) and \(J(M)=O((\log y)^2)\) when \(y\ge\log M\) and \(\log y\ge1\). With \(B=O(L^{2/3}(\log L)^{8/3})\), the joint removal costs at most \(pL/16\). Before the gcd restriction, the result permits every denominator order cutoff up to \(U\) and every numerator cutoff up to \(\lfloor\exp(cL^{1/3}/(\log L)^{8/3})\rfloor\) for some fixed \(c>0\). This controls the signed mass left by both deletions. [Exceptional primes](ThetaBoundedOrderPrimes.lean) · [Scales](ThetaTwoOrderScales.lean) · [Uniform support budget](ThetaPrimeCoordinateBudget.lean) · [Variable thresholds](ThetaTwoOrderObstruction.lean)

## Passing to lowest terms

For every positive \(G\), the absolute cost of removing \(\gcd(u,v)>G\) from any masked cone is at most \(2pH_p^2/G\), where \(H_p=\sum_{n\le p}1/n\). On the full square, each common multiple condition contributes at most \(H_p^2/d^2\) in reciprocal weight. Summing over \(d>G\) proves the bound. The logarithmic choice of \(G\) costs at most \(pL/256\) eventually. Since \(G\le V\le U\) eventually and \(\operatorname{ord}_q(p)\le q-1\), each selected prime exceeds \(g\) and its factor survives cancellation. The two reduced coordinates are coprime. [Reciprocal square bound](ThetaCommonFactorBudget.lean) · [Uniform cotangent cost](ThetaReducedPairCost.lean) · [Factor survival](ThetaReducedOrderFactors.lean)

The earlier prime-support and near-rational obstructions restrict the denominator. The interior-numerator result restricts the size of \(v\). The present condition requires high-order prime factors on opposite sides of the same reduced fractions throughout a sum of negative total weight. The open upstream Hardy-row issue and the indexed continued-fraction result study the original problem through row and Euclidean-algorithm remainders. [Hardy-row issue](https://github.com/google-deepmind/formal-conjectures/issues/7589) · [Continued-fraction reduction](https://github.com/lefttosolve2/open-math-agents/pull/21388)

Codex assisted with the derivation and Lean formalization.
