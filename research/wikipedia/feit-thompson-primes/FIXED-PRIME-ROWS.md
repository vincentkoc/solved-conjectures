# Small prime factors in a fixed Feit–Thompson row

Fix a prime \(p\). For every integer \(r\ge1\), all but \(O_{p,r}(X/(\log X)^2)\) primes \(p<q\le X\) admit a prime \(\ell<q\) such that
\[
 \ell^r\le q,\qquad \ell\mid\frac{q^p-1}{q-1},\qquad
 \ell\nmid\frac{p^q-1}{p-1}.
\]
In particular this bound holds for the number of possible exceptions to the pinned Feit–Thompson nondivisibility, with a constant depending only on \(p\) when \(r=1\). For any fixed \(\varepsilon>0\), choosing \(r\ge1/\varepsilon\) gives a certificate \(\ell\le q^\varepsilon\). The fraction missing a certificate tends to zero when divided by the actual number of primes through \(X\). For every \(0\le\beta<1\), the sum of \((\log q)^\beta/q\) over primes missing such a certificate converges. The pointwise question for all prime pairs remains open in the pinned source. [Pinned problem](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/FeitThompsonPrimeConjecture.lean) · [Counts on individual primes](FeitThompsonIndividualCertificates.lean) · [Prime-relative frequencies](FeitThompsonPrimeDensity.lean) · [Weighted reciprocal sums](FeitThompsonExceptionalReciprocals.lean)

## Local certificate and exceptional count

Write \(\Phi_k(a)=(a^k-1)/(a-1)\) for prime \(k\) and integer \(a\ge2\). For each prime \(\ell\), the test for \(\ell\mid\Phi_k(a)\) is exact. Either \(a=1\bmod\ell\) and \(\ell=k\), or \(a\bmod\ell\) has multiplicative order \(k\). Consequently, every prime factor of \(\Phi_q(p)\) is at least \(q\). A prime factor of \(\Phi_p(q)\) smaller than \(q\) proves the desired nondivisibility. This certificate already appears in the OMA reductions. Stephens found a common factor for \(p=17,q=3313\) in the stronger coprimality question. Le treated the special row with smaller prime three. [Local proof](FeitThompsonPrimeRowFactors.lean) · [Earlier certificate](https://github.com/lefttosolve2/open-math-agents/pull/2411) · [Stephens](https://www.ams.org/mcom/1971-25-115/S0025-5718-1971-0297686-1/S0025-5718-1971-0297686-1.pdf) · [Le](https://intlpress.com/site/pub/files/_fulltext/journals/pamq/2012/0008/0003/PAMQ-2012-0008-0003-a005.pdf)

For \(\ell>2p\), the residue zero is forbidden by primality of \(q>\ell\). When \(\ell\equiv1\bmod p\), another \(p-1\) residues have order exactly \(p\). Thus the number \(\rho_p(\ell)\) of forbidden residues equals \(p\) in that progression and \(1\) elsewhere. With
\[
 M_p(z)=\prod_{2p<\ell\le z,\ \ell\ {\rm prime}}\frac{\ell}{\ell-\rho_p(\ell)},
\]
at most \(z+1+6N/M_p(z)\) primes \(p<q<N\) lack a certificate at primes \(\ell\le z\), provided \(1<z\) and \(z^{16p}\le N\). The proof specializes the notebook’s finite Selberg sieve to the varying local cardinalities. [Residue counts](FeitThompsonLocalResidues.lean) · [Variable sieve](FeitThompsonVariableSieve.lean) · [Finite estimate and canonical type comparison](FeitThompsonExceptionalCount.lean)

## Why two logarithms occur

The zero residue contributes the first \(\log\log z\) to \(\log M_p(z)\). The \(p-1\) additional residues contribute a second one because primes congruent to one modulo \(p\) have reciprocal sum at least \((p-1)^{-1}\log\log z-O_p(1)\). This is the lower side of the classical Mertens theorem for arithmetic progressions. The Lean proof uses Mathlib’s Dirichlet theorem. For a fixed reduced residue class modulo \(m\), its prime logarithmic Dirichlet series at \(1+t\) differs from \(1/(\varphi(m)t)\) by a bounded amount on \(0<t\le1\). After truncation at \(z\), the additional error is \(O_m(1/(t^2\log z))\). Differentiating a finite sum of discounted prime reciprocals and comparing its values at \(t=1/\log z\) and \(t=1\) gives the stated lower bound. [Williams, 1974](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf) · [Bounded remainder at the pole](FeitThompsonPrimePole.lean) · [Truncation error](FeitThompsonTruncatedPole.lean) · [Progression estimate](FeitThompsonProgressionMertens.lean)

In particular \(M_p(z)\gg_p(\log z)^2\). Choosing \(z=\lfloor N^{1/(16K)}\rfloor\), \(K\ge p\), gives the row count. With \(K\ge r\) as well, every \(q>z^r\) and every \(\ell\le z\) satisfy \(\ell^r\le q\). The \(q\le z^r\) contribute a smaller error. The implied constants depend on the fixed smaller prime. [Sieve product](FeitThompsonSieveDimension.lean) · [Cutoff](FeitThompsonPolynomialCutoff.lean) · [Original exceptional count](FeitThompsonPrimeRowCount.lean)

## Replay

An independent kernel replay checked 22 modules and 57 fully qualified axiom reports. Every report used a subset of `propext`, `Classical.choice` and `Quot.sound`. The main declarations are in `FeitThompsonPrimeConjecture.PrimeRows`. Theorem `original_type` compares directly with the pinned statement. Run the notebook’s `scripts/replay-research` in the pinned Lake environment with `FeitThompsonPrimeDensity FeitThompsonExceptionalReciprocals`. [Other active reductions](https://lefttosolve.com/p/FeitThompsonPrimeConjecture.feit_thompson_primes)
