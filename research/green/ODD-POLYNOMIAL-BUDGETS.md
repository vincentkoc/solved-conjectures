# Odd-degree size budgets

Let \(A\) be a polynomial with natural coefficients and odd degree. Fix \(H\ge0\). The indices \(n\) for which some finite abelian group \(G\) admits an ordinary two-basis of size at most \(A(n)\) with \(A(n)^2\le 2|G|+H\) have **upper Banach density zero**. This means that their proportion in \([b,b+V)\) tends to zero uniformly over \(b\) as \(V\to\infty\). The group, its order and the basis may vary with the index. The theorem also holds for exact sizes and for dimensions \(A(n)\) of radius-two Lee lattice covers of fixed surplus. For example it applies to \(A(n)=n^3+n+1\). [All odd degrees](Green33AllOddPolynomialSizes.lean) · [Witness and lattice conventions](Green33PolynomialBudgetApplications.lean)

There is a stronger fixed-prime statement in degree \(2m+1\ge3\). Fix an odd prime \(p\) dividing the witness order. Permit an arbitrary exact size sequence \(k(n)=A(n)+o(n^m)\) and a window deficit \(H(V)=o(V^m)\). The density of admissible root indices still tends to zero for all choices of the window starts. The common threshold for both errors follows from the curvature of \(\sqrt{A}\). [Fixed-prime and unrestricted limits](Green33OddPolynomialBudgets.lean)

## The critical derivative

On the region where \(A>0\), the \(j\)-th derivative of its square root equals \(B_j A^{1/2-j}\). The polynomial numerators satisfy
\[
 B_0=1,\qquad B_{j+1}=A B_j'+(1/2-j)A'B_j .
\]
For \(0\le j\le m+1\), the leading coefficient is positive and \(\deg B_j=2mj\). At \(r=m+1\), the normalized square of the derivative is \(x B_r(x)^2/A(x)^{2m+1}\). Numerator and denominator have the same degree and positive leading coefficients, so their ratio tends to a positive finite constant. [Derivative recurrence](Green33SquareRootDerivatives.lean) · [Critical scale](Green33SquareDerivativeScale.lean)

Take \(r+1\) distinct integer offsets in a fixed-width block. Interpolating at their translates and applying Rolle's theorem \(r\) times gives integer weights \(w_i\) of sum zero and a nonzero integer multiplier, both independent of the translation. The weighted sum of the square-root values equals a fixed nonzero multiple of the critical derivative somewhere in the block. Consequently
\[
 \sqrt b\,\left|\sum_i w_i\sqrt{A(b+i)}\right|\longrightarrow K,\qquad 0<K<\infty .
\]
The unknown interior point causes no loss because its ratio to \(b\) tends to one. [Repeated Rolle](Green33RepeatedRolle.lean) · [Translated derivative](Green33TranslatedDerivative.lean) · [Positive weighted limit](Green33WeightedSquareCurvature.lean)

## From curvature to admissible indices

The quotient of order \(p\) supplies finitely many Fourier pairs \(T,U\). At a size \(k\) within \(D\) of a real square \(s^2\), one such pair forces \(sT+U\) to be within \(O_p((H+D+1)/s)\) of an integer once \(s\ge C_p(H+D+1)\). For \(s=\sqrt{A(n)}\), one has \(s\ge n^m\sqrt n\). [Prime quotient readout](Green33OddDegreeReadout.lean) · [Fourier integrality](Green33IntegralFourierOffsets.lean)

If \(T\ne0\) and all \(r+1\) samples of one pair were within \(\delta/\sqrt b\) of integers, their weighted integer sum would tend to zero and hence equal zero for large \(b\). Multiplying the error by \(\sqrt b\) then contradicts \(K|T|>0\) for sufficiently small fixed \(\delta\). At \(T=0\), the offset \(U\) has positive distance from the integers because \(U-1/2\) is an algebraic integer. There are finitely many offset sets and sign patterns in a fixed block. Each pattern therefore accounts for at most \(m+1\) indices per block beyond its threshold. [Integer separation](Green33OddNodeSeparation.lean) · [Block count](Green33OddCurvatureBlocks.lean) · [Growing errors](Green33OddPolynomialPrimeBlocks.lean)

The polynomial divisor criterion passes from these individual odd primes to all finite abelian witness orders at fixed \(H\). The affine case follows by pulling back the ordinary size density through \(an+c\), \(a>0\). Passing to budgets above the fixed initial range preserves exact sizes, and the polynomial \(2A+1\) converts the lattice-index inequality into a basis-budget inequality. [Local-to-global criterion](Green33PolynomialDivisorCriterion.lean) · [Affine transfer and lattice dimensions](Green33AllOddPolynomialSizes.lean) · [Earlier polynomial-square bound](POLYNOMIAL-SQUARE-BUDGETS.md)

This restricts polynomial size sequences at bounded additive deficit. Green 33 asks for cyclic orders approaching the counting bound with relative error tending to zero. Leung and Zhou exclude perfect radius-two lattice covers in every dimension at least three. The fixed positive surplus here permits orders below that equality. [Pinned Green 33](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean#L43-L49) · [Statement issue](https://github.com/google-deepmind/formal-conjectures/issues/1589) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/3613) · [Leung and Zhou](https://arxiv.org/abs/1808.08520) · [Defect one, He and Zhou](https://doi.org/10.1007/s10801-023-01241-7)

Numerical checks compared 144 weighted sums in odd degrees three through thirteen with the explicit leading term. All 72 comparisons at translations of at least \(10^7\) had relative error below \(10^{-5}\). The Lean 4.33.1 replay rooted at **Green33AllOddPolynomialSizes** checks 109 notebook modules. The 11 touched Lean files include 16 axiom reports. Codex assisted with the formalization. [Replay instructions](../README.md#replay)
