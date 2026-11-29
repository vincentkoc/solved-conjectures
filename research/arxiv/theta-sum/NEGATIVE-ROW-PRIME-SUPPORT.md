# Prime factors forced by a small signed theta sum

Put \(B(p)=\exp(\sqrt{\log p}/2048)\) and \(H=\lfloor B(p)^{1/4}\rfloor\). For every sufficiently large odd prime \(p\) with \(S(p)\le p\log p/100\), **more than \(B(p)/2\) distinct primes \(q\)** occur as follows. Each \(q\) divides an odd denominator \(u=2j+1<p\) whose signed lower-triangle row contributes less than \(-p/(2048u)\). Simultaneously
\[
  q\nmid ap-b,\qquad q\nmid ap+b \qquad (1\le a,b\le H).
\]
In particular the congruences \(ap\equiv\pm b\bmod q\) all fail for that \(q\). This conclusion applies to every sufficiently large hypothetical counterexample to positivity, including \(p\equiv1\bmod8\). [Prime-factor count and separation](ThetaSeparatedNegativeRows.lean) · [Pinned signed integer sum](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean) · [Berndt, Bhat, Meyer, Xie and Zaharescu](https://arxiv.org/abs/2501.03234)

## Kernel replay

Independent Lean 4.33.1 replay checked 20 modules, including the 19 notebook sources and the pinned DeepMind source. All 87 distinct axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`.

## A signed remainder for the original conjecture

Write \(w_p(v)=\cot(\pi v/(2p))\). For \(u=2j+1\), define the signed row
\[
  R_p(j)=\frac{2w_p(u)}p\sum_{k<j}w_p(2k+1)\,\sigma_p(u,2k+1),
\]
where \(\sigma_p(u,v)=1\) when the least residue of \(vp^{-1}\bmod u\) is odd and \(-1\) otherwise. There are no multiples of \(u\) among these positive numerators \(v<u\). The existing exact decomposition splits the original \(S(p)\) into this lower triangle and an upper triangle with a positive logarithmic lower bound. [Cotangent decomposition](ThetaCotangentTriangle.lean) · [Individual row](ThetaNegativeDivisorRows.lean)

Let \(E\) be the union of prime factors of the nonzero integers \(ap\pm b\) above. Retain rows whose denominator has at least one prime factor outside \(E\). At every sufficiently large odd prime with \(S(p)\le p\log p/100\), their **signed total**, including positive rows, is at most \(-p\log p/512\). An eventual strict lower bound above this threshold for that total implies the entire pinned statement \(\mathrm{conjecture\_4\_4}(n)\) for every natural \(n\). The remaining estimate is on the signed mass of the retained rows; the occurrence of individual negative rows alone does not decide the sign of \(S(p)\). [Signed transfer and pinned implication](ThetaSeparatedNegativeRows.lean) · [Existing Hardy-sum reduction](https://github.com/google-deepmind/formal-conjectures/issues/7589)

## Removing prescribed primes

The exclusion is uniform over all finite sets \(P\) of at most \(B(p)\) primes. Under the same small-\(S\) hypothesis, rows with a prime factor outside \(P\) still total at most \(-p\log p/512\). Among those rows, the ones satisfying \(R_p(j)<-p/(2048u)\) total at most \(-p\log p/1024\). Thus the union of prime factors of all such strongly negative denominators has cardinality greater than \(B(p)\). [Signed mass, biased mass and support](ThetaNegativeRowPrimeSupport.lean) · [Reciprocal threshold](ThetaBiasedDenominators.lean)

For every positive integer \(p\) and every finite prime set \(P\), dropping the rows supported entirely on \(P\) changes the lower triangle by at most
\[
  476p\log^2\!\bigl(5+|P|\log p\bigr).
\]
Indeed \(M=\prod_{q\in P}q^{\lfloor\log_q p\rfloor}\) is divisible by every \(u\le p\) supported on \(P\), and \(\log M\le |P|\log p\). Each removed row has absolute value at most \(2p(1+\log u)/u\). Summing over the divisors of \(M\) allows the uniform log-weighted divisor bound from the notebook to apply. With \(|P|\) bounded by any fixed power of \(\log p\), the cost is \(O(p(\log\log p)^2)\). [Finite cost](ThetaPrimeSupportRemoval.lean) · [Common multiple](ThetaPrimeSupportEnvelope.lean) · [Divisor bound](ThetaDivisorBudget.lean)

There are at most \(4H^2\log(p^3)\) exceptional primes when \(H<p\). Each of the \(H^2\) pairs gives two nonzero linear forms bounded by \(p^3\), and a positive integer \(m\) has at most \(2\log m\) distinct prime divisors. The chosen \(H\) makes this cost at most \(B(p)/2\) eventually. Subtracting it from the forced prime support proves the count. [Finite exceptional set](ThetaPrimeRationalSeparation.lean) · [Choice of cutoff](ThetaRationalBoxScale.lean)

Codex assisted with the derivation and Lean formalization.
