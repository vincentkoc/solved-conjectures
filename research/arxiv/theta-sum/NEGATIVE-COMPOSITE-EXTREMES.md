# The maximal negative order of the theta sum on odd denominators

For the signed integer sum \(S(n)\) of Berndt, Bhat, Meyer, Xie and Zaharescu, set
\[
 M(X)=\max\bigl(\{1\}\cup\{-S(n)/n:X<n\le2X,\ n\text{ odd}\}\bigr).
\]
Then
\[
 \lim_{X\to\infty}\frac{\log M(X)}{\log X/\log\log X}=\log 2 .
\]
The limit holds in every sufficiently large dyadic block. For each \(b>\log 2\), all sufficiently large odd \(n\) also satisfy \(|S(n)|/n\le\exp(b\log n/\log\log n)\). The lower bounds below supply composite witnesses. The original positivity question for odd primes remains open. [Unconditional dyadic maximum](ThetaNegativeDyadicMaximum.lean) · [Absolute pointwise upper bound](ThetaCompositeExtremeUpper.lean) · [Pinned original sum](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean)

**Repeated negative peaks in short intervals.** Fix \(0<\theta\le1\) and \(s\ge1\). For each \(0<\eta<\theta\log 2/s\), every sufficiently large interval \((X,X+X^\theta]\) contains \(s\) consecutive odd composite integers \(n,n+2,\ldots,n+2(s-1)\) satisfying
\[
  \frac{S(n+2j)}{n+2j}\le -\exp\!\left(\eta\frac{\log X}{\log\log X}\right)
  \qquad(0\le j<s).
\]
The matching upper constant \(\log 2\) above is for a single maximum in a dyadic block. The short-interval and simultaneous lower bounds have their own stated constants. [Fixed-length simultaneous peaks](ThetaNegativeCompositePeaks.lean)

**Growing runs.** Fix \(A>0\) and \(0<c<\theta\log 2/2\). Every sufficiently large \((X,X+X^\theta]\) contains a run of \(\lfloor c\log X/(\log\log X)^2\rfloor\) consecutive odd composites, all satisfying \(S(m)/m\le-A(1+\log m)^2\). Both short-interval conclusions are unconditional in Lean, including the prime supply for the construction. [Growing negative runs](ThetaNegativeCompositeRuns.lean) · [Elementary prime-count lower bound](ThetaPrimeDensity.lean)

## Kernel replay

Independent Lean 4.33.1 replay checked 27 modules, including the 26 notebook sources and the pinned DeepMind source. All 133 distinct axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`.

## Why the extremal constant is log two

Pillai's gcd sum \(G(n)=\sum_{j=1}^n\gcd(j,n)\) governs the original theta sum up to a uniform error of order \(n(1+\log n)^2\). Its normalized prime factor at \(p^v\) equals \(1+v(1-1/p)\). Each distinct prime divisor \(p\ge P\) therefore supplies a factor of at least \(2-1/P\), regardless of the other prime factors. [Uniform signed error](ThetaCompositePowers.lean) · [Factor lower bound and sign threshold](ThetaCompositeFactorThreshold.lean) · [Earlier sparse composite constructions](COMPOSITE-DENOMINATORS.md)

For an upper bound split the primes dividing \(n\) at \(y=(\log n)^\delta\), with \(0<\delta<1\). Each small prime has exponent at most \(\log n/\log 2\). For the remaining primes use \(1+v\le2^v\) and \(\sum_{p\mid n}v_p(n)\log p=\log n\). This yields
\[
 \log(G(n)/n)\le (y+1)\log(1+\log n/\log 2)
                  +\frac{\log 2}{\log y}\log n.
\]
The first term is \(o(\log n/\log\log n)\). Taking \(\delta\) arbitrarily close to one gives the upper constant. This is the classical divisor-function maximal-order argument applied directly to the gcd correction. [Finite logarithmic estimate](ThetaCompositeMassOrder.lean) · [Ramanujan, *Highly composite numbers*, §§1–2](https://doi.org/10.1112/plms/s2_14.1.347)

To force \(s\) large negative values, assign disjoint sets of \(k\) primes to the \(s\) offsets. Use primes between a large fixed \(P\) and \(D\log X\). An elementary Chebyshev lower bound supplies enough for every fixed budget \(sk\le\alpha\log X/\log\log X\). The Chinese remainder theorem produces an odd starting point just above \(X\) with every assigned divisibility. The product of the moduli, including the parity condition, bounds the distance to this starting point. Choosing \(\alpha<\theta\) leaves room in the interval for the entire block. Fixed \(s\) permits \(k\) of order \(\log X/\log\log X\), whereas a growing run uses \(k\) just above \(2\log\log X/\log(2-1/P)\) at each offset. The resulting gcd contributions dominate the squared logarithmic Fourier error. [CRT block construction](ThetaNegativeRunCRT.lean) · [Prime and modulus budgets](ThetaNegativeRunBudget.lean) · [Comparison with the theta error](ThetaNegativePeakScales.lean)

## Comparison with earlier results

The paper reports explicit negative composite values and suggests that \(S(n)/n\) is unbounded below. The earlier notebook verifies this on primorials and on powers of bases with at least three distinct prime factors. Its comparison section also derives the requisite uniform error from the authors' row identities and published Hardy-sum estimates. The present conclusions quantify the greatest negative value in each dyadic interval and construct long simultaneous runs. Chidambaraswamy and Sitaramachandrarao already proved the corresponding global limsup with constant \(\log 2\) for the normalized gcd sum itself. Tóth records their squarefree extremizing sequence. Here the dyadic lower bound and the short-interval runs concern the original signed theta sum. [Chidambaraswamy and Sitaramachandrarao, Theorem 4.1](https://geodesic.mathdoc.fr/item/MOMA_1985__99_178210/) · [Tóth, equation (2.21) and proof of Theorem 2.5.7](https://real-d.mtak.hu/1119/7/dc_1520_18_doktori_mu.pdf) Searches of DeepMind, OMA, the LTS target and the paper did not identify a matching theta-sum theorem on 2026-11-28. [Paper, §3](https://arxiv.org/pdf/2501.03234v3#page=6) · [Earlier comparison and Hardy-sum sources](COMPOSITE-DENOMINATORS.md#verification-and-comparison) · [DeepMind prime reduction](https://github.com/google-deepmind/formal-conjectures/issues/7589) · [LTS target](https://lefttosolve.com/p/Arxiv.2501.03234.conjecture_4_2.R1.H1) · [OMA finite certificate](https://github.com/lefttosolve2/open-math-agents/pull/34398)
