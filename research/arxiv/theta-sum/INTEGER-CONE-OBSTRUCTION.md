# An integer witness in a sublinear rectangle

Define
\[
 m(p)=\left\lfloor\frac{\sqrt{\lfloor\log_2p\rfloor}}{32}\right\rfloor,\qquad Y=2^{m(p)}.
\]
Take odd \(u\le p^{27/32}\), odd \(v\le p^{3/32}\), and retain only \(Yv<u\). In each retained cell put \(+\lfloor p^2/(uv)\rfloor\) if the least residue of \(v p^{-1}\pmod u\) is odd, and its negative otherwise. Write \(W(p)\) for the sum. All cutoffs and summands have natural-number implementations. The rectangle has at most \(p^{15/16}\) candidate cells. The evaluator shares one modular inverse per denominator. This counts cells, without asserting a bit-complexity bound. [Integer evaluator](ThetaAspectIntegerRectangle.lean) · [Cutoffs](ThetaAspectNaturalCutoffs.lean) · [Witness and cell count](ThetaAspectIntegerObstruction.lean)

For every sufficiently large odd prime,
\[
 S(p)\le \tfrac1{100}p\log p
 \quad\Longrightarrow\quad
 W(p)<-\tfrac{\pi^2}{24}p^2\log p .
\]
In particular, an eventual lower bound by the threshold on the right implies every fixed linear lower bound in the pinned conjecture. The estimate applies to primes \(1\bmod 8\). Whether the witness always clears the threshold remains open. The earlier full rectangle estimates approximate the whole sum using both sides of the diagonal. Here the integer tests only a strict cone whose aspect grows without bound. [Exact implications](ThetaAspectIntegerObstruction.lean) · [Geometric obstruction](EXPONENTIALLY-SEPARATED-TRIANGLE.md) · [Full rectangle](SUBLINEAR-ARITHMETIC-RECTANGLE.md) · [Pinned definitions](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean)

## Kernel replay

Independent Lean 4.33.1 replay checked 62 modules, including the 61 notebook sources and the pinned DeepMind source. All 203 distinct axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`.

## Accuracy for every aspect ratio

Let \(R_Y(p)\) be the exact signed cotangent sum restricted to \(Yv<u\). Fix \(0<t\le1/6\) and \(\eta>0\). Uniformly over all positive integers \(Y\), the evaluator \(W_{Y,t}(p)\) with cutoffs \(p^{3/4+t}\), \(p^t\) and integer scale \(p^2\) satisfies
\[
 \left|\frac{R_Y(p)}p-\frac8{\pi^2}\frac{W_{Y,t}(p)}{p^2}\right|
 \le29p^{-t+\eta}
\]
at every sufficiently large odd prime. Its enclosing rectangle has at most \(p^{3/4+2t}\) cells, sublinear for \(t<1/8\). The corresponding rational sum has error at most \(28p^{-t+\eta}\). At \(t=1/6\) the accuracy exponent is \(1/6\) and the cell exponent is \(13/12\). The bound for \(R_Y\) does not require a bound on \(Y\). [Uniform power estimate](ThetaAspectPrecision.lean) · [Cell exponents](ThetaRectangleScales.lean)

For the specified dyadic \(Y\) and \(t=3/32\), for each fixed \(\varepsilon>0\),
\[
 \left|\frac{S(p)}p-\frac12\log p-\frac8{\pi^2}\frac{W(p)}{p^2}\right|
 \le (1/8+\varepsilon)\log p
\]
eventually along the odd primes. The \(1/8\) allowance comes from dropping pairs outside the strict cone. The integer evaluation of the retained cone has power-saving error. If \(p\ge 2^{(32n)^2}\), the chosen aspect satisfies \(Y\ge 2^n\). [Geometric model](ThetaAspectIntegerObstruction.lean) · [Growth of the integer aspect](ThetaAspectNaturalCutoffs.lean)

## The finite estimate

The strict inequality \(Y(2k+1)<2j+1\) defines a denominator interval starting at \(\lceil Y(2k+1)/2\rceil\) for each numerator. After transposition, interval completion controls discarded denominators uniformly in \(Y\). For the discarded numerators, the outer divisor-incidence estimate allows each row interval to end at its own geometric cutoff. Partial summation in both directions preserves cancellation. [Column intervals](ThetaAspectColumns.lean) · [Weighted completion](ThetaAspectColumnCompletion.lean) · [Denominator tail](ThetaAspectDenominatorTail.lean) · [Numerator tail](ThetaAspectNumeratorTail.lean)

In the retained cone \(v<u\), replacing the two cotangents by their reciprocal approximations costs at most \(u/v\) per product. With \(J,K\) odd-index counts, the total normalized cost is at most \(4J^2H_K/p^2\), where \(H_K\) is the harmonic number. Rounding at integer scale \(Q\) costs at most \(JK/Q\) in the rational sum. Taking \(Q=p^2\) preserves the power saving. [Linearization](ThetaAspectRationalRectangle.lean) · [Finite bound](ThetaAspectUniformApproximation.lean) · [Power budget](ThetaAspectPowerBudget.lean) · [Rounding](ThetaAspectIntegerRectangle.lean)

The conjecture concerns the signed sum of Berndt, Bhat, Meyer, Xie and Zaharescu. The open Hardy-row and even-continued-fraction reductions use different witnesses. [Primary paper](https://doi.org/10.1007/s00025-025-02584-2) · [Hardy-row issue](https://github.com/google-deepmind/formal-conjectures/issues/7589) · [Even-continued-fraction reduction](https://github.com/lefttosolve2/open-math-agents/pull/21388)

Codex assisted with the derivation and Lean formalization.
