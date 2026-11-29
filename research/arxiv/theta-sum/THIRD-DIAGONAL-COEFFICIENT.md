# A power-saving sign test and the third diagonal coefficient

For an odd prime \(p\), let \(T_p\) be the [signed integer rectangle](SUBLINEAR-ARITHMETIC-RECTANGLE.md) on odd indices \(u\le p^{5/6}\) and \(v\le p^{1/12}\). Its summands are \(\sigma_p(u,v)\lfloor p/(uv)\rfloor\). Put
\[
  C_p=-\frac{\pi^2 p}{8}\bigl(\tfrac12\log p+C_{\rm diag}\bigr).
\]
For every fixed \(\eta>0\), all sufficiently large odd primes satisfy
\[
  \left|S(p)-\frac8{\pi^2}(T_p-C_p)\right|\le32p^{11/12+\eta}.
\]
Consequently \(T_p>C_p+4\pi^2 p^{11/12+\eta}\) certifies \(S(p)>0\), and \(T_p<C_p-4\pi^2 p^{11/12+\eta}\) certifies \(S(p)<0\). The rectangle uses at most \(p^{11/12}\) integer terms. This gives two sufficient sign tests and a necessary condition on \(T_p\) for a zero. Determining which side contains every prime remains open. [Original integer and sign transfer](ThetaPrimeApproximationRate.lean) · [Pinned DeepMind declarations](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean) · [Berndt, Bhat, Meyer, Xie and Zaharescu](https://doi.org/10.1007/s00025-025-02584-2)

The exact divisible term \(D(n)\) in the notebook's cotangent decomposition has the expansion
\[
  D(n)=\tfrac12 n\log n + C_{\rm diag}n + C_0 + o(1)\quad(n\to\infty).
\]
This holds along all natural denominators. The coefficient \(C_0\) is strictly negative, with
\[
  -\frac{\pi^2\log 2}{16}\le C_0\le -\frac{\pi^2\log 2}{24}.
\]
A certified order-ten evaluation sharpens the constant to \(-0.2940777<C_0<-0.2940766\). Thus for every sufficiently large natural \(n\), the amount by which \(\tfrac12 n\log n+C_{\rm diag}n\) exceeds \(D(n)\) lies strictly between 0.2940766 and 0.2940777. The original prime sum also has an off-diagonal contribution. [Exact divisible contribution](ThetaDivisibleDiagonal.lean) · [Third term](ThetaDiagonalThirdTerm.lean) · [Decimal interval and eventual diagonal gap](ThetaDiagonalCertifiedValue.lean) · [Sign and gap](ThetaDiagonalThirdSign.lean)

## Kernel replay

Independent Lean 4.33.1 replay checked 97 modules, including the 96 notebook sources and the pinned DeepMind source. All 355 distinct axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`.

## Why the coefficient has a sign

For \(x>0\), set \(w(x)=\cot(\pi\min(x,1)/2)\), \(L=2/\pi\), and \(A_o(x)=\sum_{u\ge1,\,u\text{ odd}}w(ux)\). With \(c=(\gamma+\log 2+\log(2/\pi))/2\), subtract \(4(c-\frac12\log x)/(\pi^2x^2)\) from \(w(x)A_o(x)\). The scaled sum of this difference over the odd mesh is exactly the diagonal remainder. A midpoint estimate cancels the endpoint terms of the odd harmonic numbers and the regular part of the cotangent. On the mesh the remaining difference is bounded by a constant times \(x^{-1/2}\) near zero and \(x^{-3/2}\) at infinity. Dominated convergence identifies \(C_0\) with its improper integral. [Row cancellation](ThetaDiagonalRowCancellation.lean) · [Sampled bounds](ThetaDiagonalDefectBounds.lean) · [Improper midpoint limit](ThetaImproperMidpoints.lean)

Writing \(A_o(x)=A(x)-A(2x)\) for the full system of dilates separates an integrable error \(E(x)-2E(2x)\), whose integral is zero. What survives is
\[
  -C_0=\int_0^1\bigl(L/x-w(x)\bigr)A_o(x)\,dx.
\]
The integrand is nonnegative. Each odd dilate \(u\) contributes between \(\log 2/(3u^2)\) and \(\log 2/(2u^2)\), by the inequalities \(y/3\le 1/y-\cot y\le y/2\) and the moment \(\int_0^{\pi/2}y\cot y\,dy=(\pi/2)\log 2\). Summing over odd \(u\) gives the displayed bounds. [Dilation identity](ThetaAllMultiplesProfile.lean) · [Integrability at both ends](ThetaFullProfileError.lean) · [Odd moment mass](ThetaDiagonalMomentMass.lean)

## Finite evaluation

Write \(Z_r=\zeta(2r+2)\), \(O_r=(1-2^{-2r-2})Z_r\) and \(b_r=Z_r/(4^r\pi)\). Define
\[
  P_N=\sum_{r<N} b_r O_r\left(\frac{2}{\pi(2r+1)}
      -\sum_{s<N}\frac{b_s}{2r+2s+3}\right).
\]
Then \(\lvert P_N+C_0\rvert\le\tfrac12\,4^{-N}\). All zeta arguments are positive even integers. Euler's Bernoulli formula therefore gives a finite expression in \(\pi\) and rational numbers. [Remainder bound](ThetaDiagonalBernoulliApproximation.lean) · [Bernoulli values and the odd Euler factor](ThetaDiagonalBernoulliValues.lean)

For \(N=10\) we enclose \(\pi\) between the rational endpoints 3.14159265 and 3.14159266. The positive and negative parts of \(P_{10}\) each have nonnegative rational coefficients. Evaluating them at opposite endpoints, adding the truncation interval, and checking the rational inequalities gives the decimal enclosure above. The table through \(B_{20}\) is verified against the Bernoulli recurrence inside Lean. [Rational enclosure](ThetaDiagonalRationalEnclosure.lean) · [Exact rational arithmetic](ThetaDiagonalNumericalData.lean) · [Checked Bernoulli table](ThetaDiagonalBernoulliTable.lean)

The cotangent partial fractions have ratio at most \(1/4\) on the required half interval. Truncating them controls the original positive outer mass by a relative error \(4^{-N}\). For each retained power, a change of variables gives the odd Euler factor. Integrating the same finite polynomial on \([0,1]\) bounds the second truncation. These estimates have opposite signs, giving the displayed absolute error. [Partial fractions](ThetaCotangentDefectSeries.lean) · [Geometric truncation](ThetaCotangentDefectPolynomial.lean) · [Ordinary moments](ThetaOddDilatedMoments.lean) · [Polynomial integrals](ThetaDiagonalMomentPolynomial.lean) · [Mathlib cotangent expansion](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Trigonometric/Cotangent.lean)

Codex assisted with the derivation and Lean formalization.
