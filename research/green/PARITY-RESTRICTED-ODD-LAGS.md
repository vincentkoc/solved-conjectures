# Parity-restricted lag correlations of near-flat signs

Pair adjacent coefficients of a signing of length \(N=2n\) as \((f(1),f(2)),(f(3),f(4)),\ldots\). Let \(q\) be the fraction of these pairs that agree. If the pinned one-based Fourier sum \(P(\theta)=\sum_{j=1}^N f(j)e^{2\pi i j\theta}\) has fourth moment at most \((1+\eta)N^2\), then
\[
 \left|q-\tfrac12\right|
 \le \frac1\pi+\frac12\sqrt{(1-4/\pi^2)\eta}.
\]
Consequently every limit point of these fractions lies in \([1/2-1/\pi,1/2+1/\pi]\) along any such family with \(\eta\to0\). The uniform upper bound \(|P(\theta)|\le(1+\varepsilon)\sqrt N\) alone gives the displayed estimate with \(\eta=(1+\varepsilon)^2-1\). These are necessary conditions on coefficients. The existence of signs with the pinned two-sided near-flatness property remains open. [Green 84 at the campaign pin](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/84.lean)

## Arbitrary odd lags

For an odd positive lag \(d\) and parity \(p\in\{0,1\}\), write \(S_{d,p}=\sum_j f(j+d)f(j)\) over starts \(j\equiv p\bmod2\) for which both indices lie in \([1,N]\). Let \(D\) be any finite set of positive odd lags, choose arbitrary real weights \(b_d\), and put \(L=\int_0^1|\sum_{d\in D}b_d\sin(2\pi d x)|\,dx\). Then
\[
 \left|2\sum_{d\in D} b_dS_{d,p}\right|
 \le LN+\sqrt{\left(\sum_{d\in D}b_d^2-L^2\right)
                    \left(\int_0^1|P(x)|^4\,dx-N^2\right)} .
\]
For one unit-weight lag, \(L=2/\pi\) independently of its size. For the first \(m\) odd lags with unit weights, \(L=(2/\pi)\sum_{j=0}^{m-1}(2j+1)^{-1}\). These constants evaluate the sine integrals exactly. Optimality over binary coefficient sequences remains a separate question. The underlying weighted inequality also holds for arbitrary real coefficients on finite subsets of the nonnegative integers, with \(N\) replaced by the sum of squared coefficients.

## Proof

The ordinary lag is a cosine coefficient of \(V=|P|^2\). For odd \(d\), the alternating lag is a sine coefficient of the imaginary part of \(P(x)\overline{P(x+1/2)}\). Adding or subtracting the two selects the starting parity. The absolute value of the latter imaginary part is at most \((V(x)+V(x+1/2))/2\). The absolute sine window is invariant under that half-turn. If \(C\) and \(S\) are the weighted cosine and sine windows, the two test functions \(\pm C+|S|\) each have mean \(L\) and squared integral \(\sum b_d^2\). Centering and applying Cauchy–Schwarz gives the estimate. For consecutive odd modes, \(2\sin u\sum_{j<m}\sin((2j+1)u)=1-\cos(2mu)\) fixes the sign on each half-period and evaluates the absolute integral.

Jedwab, Katz and Schmidt study ordinary aperiodic correlations and merit factors. El Abdalaoui and Nadkarni give restrictions on the frequency of individual signs, and Erdélyi studies the conjugate reciprocal of ultraflat polynomials. The tests above concern correlations with a specified parity of the starting index. OpenAI proved the asymptotically minimal upper peak and the resulting unbounded merit factor. Open Math Agents formalized the Golay conclusion. The deterministic estimates here use the Fourier and signing definitions directly. [Jedwab, Katz and Schmidt](https://arxiv.org/abs/1205.0626) · [El Abdalaoui and Nadkarni](https://arxiv.org/abs/1606.05852) · [Erdélyi](https://arxiv.org/abs/1810.04287) · [OpenAI preprint](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Asymptotically-minimal-maxima-of-real-Littlewood-polynomials-September-23-2026/paper.pdf) · [OMA proof](https://github.com/lefttosolve2/open-math-agents/pull/2240)

## Verification

Run the notebook’s focused replay for `Green84AlignedPairs` from its documented pinned Lake environment. The host comparison expands both Littlewood and Golay theorem types and checks the finite estimates using the literal one-based Fourier sum. All 12 notebook modules were rebuilt and independently kernel-replayed under their exact module names on Lean 4.33.1. The 95 named axiom reports use only axioms among `propext`, `Classical.choice` and `Quot.sound`. The original host dependency inventory covers 283 tracked sources and 1,415 object components. The numerical cross-check covers all signings up to simultaneous negation at lengths 6, 9 and 12, both starting parities, and each initial odd window. Independent receipt SHA-256 `b44d37d7b89231b654bc4e340e4121003b501601e833ad2d0afb0ae3fc2263dd`.
