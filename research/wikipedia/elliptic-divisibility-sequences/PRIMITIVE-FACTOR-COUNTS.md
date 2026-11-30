# Prime factors in translated intervals of elliptic divisibility sequences

Let $W$ be a normalized nonsingular elliptic divisibility sequence in the pinned DeepMind sense, with $W_n\ne0$ at every nonzero integer index. Write $\omega(m)$ for the number of distinct prime factors of $m$. Assume Silverman’s primitive-divisor conclusion for $W$. For each $0\le c<\log 2$ there is $C_c>0$ such that, for all sufficiently large $H$ and every $A\ge0$,
$$
\#\{A<n\le A+H:\omega(|W_n|)<(\log H)^c\}\,\log\log H\le C_c H .
$$
Here $A,H$ are natural numbers. The constant depends only on $c$. The threshold in $H$ may depend on the sequence. In particular, the exceptional proportion tends to zero even when the starting index is an arbitrary function of $H$. [Translated count and density](EllipticTermFactorFrequency.lean)

## From index divisors to term factors

For every positive divisor $d$ of $n$ at which a primitive prime exists, choose one such prime. It divides $W_n$ because $W_d\mid W_n$. Distinct $d$ give distinct primes by the first-occurrence condition. This injection works for any integer divisibility sequence at a nonzero term. If every $d\ge B$ has a primitive prime, at most $B$ divisors of $n$ go uncounted. Consequently, for every $n>0$,
$$
2^{\omega(n)}\le \tau(n)\le \omega(|W_n|)+B .
$$
[Primitive-prime injection](EllipticPrimitiveFactorCount.lean) · [Divisor bound](EllipticIndexAmplification.lean)

Put $L=\log\log H$. Sample the prime divisors of each index up to $\lfloor H^{1/4}\rfloor$. Their reciprocal mass lies between $L-E$ and $2(L+E)$ for an absolute $E$. The translated second-moment bound for divisibility by distinct primes gives, for each $\varepsilon>0$ and every sufficiently large $H$, at most $28H/(\varepsilon^2 L)$ indices with $\omega(n)\le(1-\varepsilon)L$, uniformly in $A$. Choose $\varepsilon=(\log2-c)/(2\log2)$. Then $2^{(1-\varepsilon)L}$ eventually exceeds $(B+1)(\log H)^c$, which gives the stated bound. [Reciprocal prime mass](EllipticIndexPrimeMass.lean) · [Uniform second moment](EllipticIndexConcentration.lean)

## Source and scope

Joseph H. Silverman proved eventual existence of primitive divisors in 1988. The formal implication takes his statement as an argument. Both its type and the original Einsiedler–Everest–Ward prime-terms conjecture are compared with the pinned declarations by reflexivity. The finiteness of prime terms, including at prime indices, remains open in general. Everest and Ward had already restricted prime terms to finitely many composite indices. Samuel Kahessay’s OMA reduction uses a primitive at a large proper divisor and a different primitive at the composite index. The count above uses all eligible divisors and quantifies growth of the number of factors. [Silverman](https://doi.org/10.1016/0022-314X(88)90019-4) · [Einsiedler, Everest and Ward](https://doi.org/10.1112/S1461157000000772) · [Everest and Ward](https://ueaeprints.uea.ac.uk/id/eprint/19703/) · [Kahessay’s reduction](https://github.com/lefttosolve2/open-math-agents/pull/117571) · [Pinned definitions and statements](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/EllipticDivisibilitySequence.lean)

## Verification

From the pinned Formal Conjectures Lake environment, with `runner` the path to this notebook’s `scripts/replay-research`, run

```sh
lake env python3 "$runner" EllipticTermFactorFrequency
```

The independent replay covers 24 modules and 51 named axiom reports, including 11 in the five proof modules. Every report uses only the standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`.
