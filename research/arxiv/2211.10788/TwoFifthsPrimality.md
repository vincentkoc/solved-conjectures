# Two-fifths order certificates for Lucas–Fibonacci prime values

Let $N$ be the upper neighbor $F_{2t}+L_{2t+1}$ or the lower neighbor $F_{2t}+L_{2t-1}$ with $t\ge1$. Write $N=HR+1$ using the half-index factorization. On the upper diagonal $R=F_t$ for even $t$ and $R=L_t$ for odd $t$. On the lower diagonal these choices reverse. An order certificate for $J$ is an element $a$ of $\mathbb Z/N\mathbb Z$ with $a^J=1$ such that $a^{J/q}-1$ is a unit for each prime $q\mid J$. [Half-index factorization and certificate](LucasFibonacciHalfIndexCertificates.lean)

If $R=dJ$, $J>0$ and $2039d^4\le J$, then $N$ is prime exactly when it has an order certificate for $J$. The simpler sufficient condition $8156N^2\le J^5$ depends only on the candidate and its chosen divisor $J\mid R$. With $J=R$ the certificate works at every positive even index on both diagonals except for the upper value $14$ at $2t=4$. There $R=1$ and the composite has a certificate. [Partial factor criteria](HosoyaTwoFifthsPrimality.lean) · [Exact full-factor criterion](HosoyaCompleteHalfOrderTest.lean)

An order certificate forces $J\mid p-1$ for each prime $p\mid N$. If $N$ is composite, its least prime factor has the form $p=kJ+1$ with $0<k<4d$, by $p^2\le N$ and $H\le13R$. Cassini gives $N\mid A H^2+B+C R^2$, where $(A,C)=(1,-55)$ for the Fibonacci factor and $(-5,11)$ for the Lucas factor. The middle coefficient is $-44$ for even $t$ and $44$ for odd $t$. Reducing modulo $p$ gives $dH\equiv k$ and $kR\equiv-d$. Thus $p$ divides
$$A k^4+B k^2d^2+C d^4.$$
Its discriminant as a quadratic in $(k/d)^2$ is $196\cdot11$, which is nonsquare. Its absolute value is at most $2039d^4$, less than $p$ under the stated cutoff. For $d=1$, the remaining small indices are checked against the same divisor conditions. [Cassini identity](HosoyaHalfFactorConics.lean) · [Quartic bounds](HosoyaCertificateQuartics.lean) · [Divisor argument](HosoyaPartialOrderCriterion.lean) · [Finite exceptions](HosoyaSmallHalfFactorCandidates.lean)

| Neighbor | $N$ | Certified order $J$ | Witness $a$ |
| --- | ---: | ---: | ---: |
| Upper, index 96 | 238663270054423392193 | 2403763488 | 28774094164090064852 |
| Lower, index 66 | 66165989928299 | 1762289 | 64558183767023 |

In each row $J=R/2$. Lean checks the modular powers by binary exponentiation. These indices lie inside the published computational search through 80,000. The examples give formal primality proofs of specific values. The DeepMind declaration asks whether infinitely many primes occur on the upper diagonal. That question remains open. [Evaluated certificates](HosoyaPartialPrimeWitnesses.lean) · [Ching et al.](https://arxiv.org/pdf/2211.10788#page=3) · [Pinned declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean)

## Verification

Lean 4.33.1 rebuilt 11 proof modules and a separate audit module from frozen sources. All 12 passed independent kernel replay. The 51 axiom reports covered all 23 new declarations and used only `propext`, `Classical.choice` and `Quot.sound`. All 282 compiler-resolved Formal Conjectures sources matched `f606af160664c5a10952e9a957b100a1cd45bbeb`, with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

The pinned and live DeepMind files agreed at blob `5d698657ce6cc0bce098641722c9db16e9a70ab7`. The pre-proposal search located the prime-values issue and statement PR. The earlier notebook result uses the full half-index factor. The new criterion permits a specified part of that factor and classifies the full-factor exception. Searches of OMA and 24,793 LTS records returned no matching two-fifths criterion. [Earlier certificates](https://github.com/vincentkoc/solved-conjectures/pull/90) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [OMA](https://github.com/lefttosolve2/open-math-agents) · [LTS](https://lefttosolve.com/api/solved?source=deepmind)

From the notebook root, in the pinned Formal Conjectures environment, run

```sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" HosoyaPartialPrimeWitnesses)
```

Codex assisted with the formalization.
