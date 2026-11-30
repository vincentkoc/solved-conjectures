# Small prime factors of Woodall numbers on translated progressions

Write \(W_n=n2^n-1\). Fix a positive stride \(D\), choose \(A\ge1\), and sample \(n=A+Di\) for \(0\le i<N\). For \(Y=\lfloor N^{1/4}\rfloor\), put \(L=\log\log N\) and let \(\omega_Y(w)\) count the distinct prime divisors of \(w\) through \(Y\). For each \(\varepsilon>0\), for all sufficiently large \(N\), uniformly in \(A\),
\[
 \frac1N\#\{i<N:\ |\omega_Y(W_{A+Di})/L-1|\ge\varepsilon\}
 \le \frac{8}{\varepsilon^2 L}.
\]
The translation may vary with \(N\) without any growth restriction. The same bound holds for the event that the **total** number of distinct prime factors is at most \((1-\varepsilon)L\). With \(\varepsilon=1/2\), the fraction satisfying the canonical conjunction \(1<n\) and \(W_n\) prime is eventually at most \(32/L\). Infinitude of that set remains open. [Pinned Woodall conjecture](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/WoodalPrimes.lean)

## Complete periods and moments

If \(a,g\) are each coprime to \(m\ge1\), then \((an+b)g^n\) visits **each** residue modulo \(m\) exactly \(\varphi(m)\) times among \(0\le n<m\varphi(m)\). For a primitive additive character and \(m>1\), fix the index modulo \(\varphi(m)\). The exponential factor is constant along that class. The linear coefficient is a unit times \(\varphi(m)\) and therefore nonzero modulo \(m\). Each primitive character cancels. A nontrivial imprimitive character reduces to its conductor \(d\), whose complete period \(d\varphi(d)\) divides \(m\varphi(m)\). Character orthogonality gives the count, including nonunit residues.

Substitute \(a=D2^A,\ b=A2^A,\ g=2^D\), then subtract one. For \((m,2D)=1\) and any set \(T\) of residues modulo \(m\), the number of sampled Woodall values in \(T\) differs from \(N|T|/m\) by at most \(|T|\varphi(m)\). This gives exact limiting local sieve densities. Disjoint finite sets of sieving primes also give a qualitative proof that the fraction with at most any fixed number of factors tends to zero.

For a finite set \(S\) of primes coprime to \(2D\), put \(\mu=\sum_{p\in S}1/p\) and \(C=\sum_{p\in S}p\). The bounds for \(m=p\) and for \(m=pq\) with distinct primes give
\[
 \sum_{i<N}\bigl(\#\{p\in S:p\mid W_{A+Di}\}-\mu\bigr)^2
 \le N\mu+3C^2+2C.
\]
For \(p\le Y\), one has \(C^2\le N\). The difference between \(\mu\) and \(L\) is bounded by a constant \(E_D\) using the [fourth-root prime-weight estimate](https://github.com/vincentkoc/solved-conjectures/pull/1009). Restoring the primes dividing \(2D\) changes each count by at most \(h=\omega(2D)\). The finite theorem uses \(N\ge16,\ E_D+5\le L,\ 2(E_D+h)\le\varepsilon L\). Here \(E_D\) is the Lean definition `meanError D`. Chebyshev's inequality gives the exception bound.

## Relation to earlier work

Keller reports Suyama’s observation that Hooley’s density-zero argument for prime Cullen numbers extends to generalized sequences including Woodall numbers. The ordinary zero-density consequence is classical. Waldo and Zhu count fibers of \(xg^x\) modulo odd prime powers. The estimates above concern arbitrary coprime moduli, translated progressions, and a growing prime cutoff. The desk reduction to prime indices addresses infinitude. [Keller, p. 1739](https://doi.org/10.1090/S0025-5718-1995-1308456-3) · [Waldo and Zhu](https://arxiv.org/abs/1509.00412) · [Desk reduction](https://github.com/lefttosolve2/open-math-agents/pull/149950)

## Lean declarations

In `WoodallPrimes.ResidueDistribution`, `exception_bound`, `normal_order`, `few_all_bound`, and `prime_index_bound` give the quantitative conclusions. The declarations `complete_count`, `progression_error`, `missing_density`, and `few_factors_density` give the finite-period and fixed-sieve results. The declaration `original_type` compares the exact pinned conjecture with the affine exponential specialization by type.

An independent Lean 4.33.1 replay checked 29 fresh objects, including both pinned canonical files, and 76 named axiom reports. All reported axioms belong to `propext`, `Classical.choice`, and `Quot.sound`.

With `runner` the absolute path to this notebook’s `scripts/replay-research`, run in the pinned checkout.

```sh
lake env python3 "$runner" WoodallSmallPrimeNormalOrder WoodallDistinctPrimeFactors
```
