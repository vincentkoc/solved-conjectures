# The upper cotangent triangle has the full logarithmic main term

For the original signed theta sum \(S(p)\) of Berndt, Bhat, Meyer, Xie and Zaharescu, write \(S(p)=U(p)+R(p)\), with \(U\) the cotangent triangle \(v\ge u\) and \(R\) its complement \(v<u\). Along all odd primes,
\[
  U(p)=\tfrac12p\log p+O(p\log\log p).
\]
Thus \(U(p)/(p\log p)\to1/2\). The former pointwise lower estimate for \(U\) was \(3p\log(p/6)/(4\pi^2)\). The new estimate computes its leading coefficient and controls both sides uniformly. The difference between \(U(p)\) and the exact divisible diagonal \(D(p)\) is at most \(512p[1+\log(1+\log p)]\) for all sufficiently large odd primes. The original \(S(p)-R(p)-\tfrac12p\log p\) satisfies the same estimate with 513. [Original-sum estimate](ThetaUpperTriangleMainTerm.lean) · [Limit along all odd primes](ThetaCalibratedLowerTriangle.lean) · [Exact decomposition and former lower bound](COTANGENT-TRIANGLE.md) · [Pinned definition](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean)

## Kernel replay

Independent Lean 4.33.1 replay checked 39 modules, including the 38 notebook sources and the pinned DeepMind source. All 156 distinct axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`.

## The critical lower-triangle coefficient

Fix \(3/4<\alpha<1\). Let \(B_\alpha(p)\) be the rational sum of \(\sigma_p(u,v)/(uv)\) over odd \(1\le v<u\le p^\alpha\), where \(\sigma_p(u,v)\) is positive when the least residue of \(vp^{-1}\bmod u\) is odd and negative otherwise. Uniformly for all sufficiently large odd primes,
\[
 \left|\frac{S(p)}p-\frac8{\pi^2}
       \left(B_\alpha(p)+\frac{\pi^2}{16}\log p\right)\right|
 \le 514\,[1+\log(1+\log p)].
\]
In particular \(S(p)\le np\) forces \(B_\alpha(p)\le-(\pi^2/16)\log p+(\pi^2/8)\{n+514[1+\log(1+\log p)]\}\). An eventual lower bound \(B_\alpha(p)\ge-b\log p\) with any \(b<\pi^2/16\) suffices for the pinned Conjecture 4.4 at every fixed natural slope. The previous sufficient constant was \(3/32\). At the critical coefficient itself the proof also accepts \(B_\alpha(p)+(\pi^2/16)\log p\ge65\pi^2[1+\log(1+\log p)]\). An unconditional lower bound for this rational triangle is still needed. [Exact upstream implication and obstruction](ThetaCalibratedLowerTriangle.lean) · [Rational cutoff and previous threshold](RECIPROCAL-CUTOFF.md) · [Original paper](https://arxiv.org/abs/2501.03234)

## Upper-triangle cancellation

Write \(u=2j+1\), \(w_p(u)=\cot(\pi u/(2p))\), and remove the terms where \(u\mid v\). With those multiples assigned sign zero, a full period of each numerator row sums to zero. Partial summation starting at \(v=u\) bounds the absolute value of the remaining upper row by \(2p/u\), including the outer weight and the original prefactor. [Exact split and row bound](ThetaUpperOpenRows.lean)

For a cutoff \(H\le p/2\), form the positive integer
\[
 M=\prod_{0<|h|,|r|\le H}|pr-h|.
\]
Its logarithm is at most \(16H^2\log p\). The total cost of all denominators dividing \(M\) is bounded by \(2p\sum_{u\mid M}1/u\). The notebook's reciprocal divisor estimate bounds the latter sum by \(2+32\log y\) whenever \(y\) is a positive integer, \(\log M\le y\) and \(1\le\log y\). [Short congruences and their common multiple](ThetaUpperResonanceModulus.lean) · [Uniform divisor mass](ThetaDivisorBudget.lean)

At any other denominator \(u\), a nonzero Fourier frequency \(t\bmod u\) gives two nonzero signed residues \(h=2t\bmod u\), \(r=2tp^{-1}\bmod u\), chosen with least absolute value. They satisfy \(u\mid pr-h\). Thus one coordinate has absolute value greater than \(H\). Each coordinate permutes the nonzero classes, so
\[
  H\sum_{t\ne0}\frac{1}{|h||r|}\le4H_{\lfloor u/2\rfloor},
\]
where \(H_n\) is the \(n\)-th harmonic number. Combining row Fourier inversion with partial summation against the decreasing cotangent bounds the total cost of these denominators by \(16p(1+\log p)^2/H\). Taking \(H=\lceil(1+\log p)^2\rceil\) gives the logarithmic error. [Frequency estimate](ThetaSeparatedRowFrequency.lean) · [Weighted rows](ThetaUpperSeparatedCost.lean) · [Finite aggregate](ThetaUpperTriangleDivisorBound.lean) · [Explicit cutoffs](ThetaUpperTriangleScales.lean)

The existing Hardy-row reduction and the even-continued-fraction reduction use different arithmetic predicates. The latter studies overshoot between a fixed-depth prefix and the final signed sum. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/7589) · [Continued-fraction reduction](https://github.com/lefttosolve2/open-math-agents/pull/21388)

Codex assisted with the derivation and Lean formalization.
