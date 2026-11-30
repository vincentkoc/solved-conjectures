# Normal order of small Wieferich primes as the base varies

Let $Y=\lfloor N^{1/4}\rfloor$. For a positive base $a$, write $W_N(a)$ for the number of primes $p\le Y$ satisfying $a^{p-1}\equiv1\pmod{p^2}$. For every fixed $\varepsilon>0$, every sufficiently large $N$, and every integer $A\ge0$, the fraction of bases $A<a\le A+N$ for which
$$
\left|\frac{W_N(a)}{\log\log N}-1\right|\ge\varepsilon
$$
is at most $8/(\varepsilon^2\log\log N)$. The length threshold is independent of the starting point. The fraction tends to zero for any sequence of starting points. All logarithms are natural.

For each fixed integer $K\ge0$, the set of bases having at most $K$ Wieferich primes in total has upper Banach density zero. Explicitly, for each $\delta>0$, every sufficiently long interval of positive integers contains at most a fraction $\delta$ of such bases. The pinned pointwise conjecture would require this set to be empty for every $K$. Infinitude for each fixed nontrivial base remains open. [Pinned declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/WieferichPrime.lean#L60-L69)

## Relation to Murata’s theorem

Leo Murata’s Theorem 1 gives the classical normal order for odd primes up to $x$ and bases $2\le a\le y$ with $y\ge x^4$. Its error window is $(\log\log x)^\delta+O(1)$ for $1/2<\delta<1$. The statement above counts the canonical prime predicate, includes $p=2$, and allows arbitrary translated intervals. The finite second-moment bound below also applies to arbitrary finite prime sets. This is a formalization of a classical varying-base phenomenon. [Murata, *Acta Arithmetica* 58 (1991), 103–111](https://doi.org/10.4064/aa-58-2-103-111) · [Theorem 1 and the local count](https://bibliotekanauki.pl/articles/1392050.pdf)

The open desk reduction requires unbounded counts for **each fixed base**. Its quantifier order differs from the density statement proved here. In the original natural-number divisibility definition every prime qualifies at base zero. The interval theorem uses positive bases. [Pointwise reduction](https://github.com/lefttosolve2/open-math-agents/pull/118989) · [Finite cutoff implication](https://github.com/lefttosolve2/open-math-agents/pull/126646)

## Proof

For a prime $p$, the positive bases it detects form exactly $p-1$ residue classes modulo $p^2$, represented by $t^p$ for $1\le t<p$. The congruences $t^p\equiv t\pmod p$ distinguish the lifts. For distinct primes, the Chinese remainder theorem identifies each pair of residue classes with one class modulo $p^2q^2$. Every class in a length-$N$ interval differs from its uniform expected count by at most one.

For a finite set $S$ of primes put $\mu=\sum_{p\in S}(p-1)/p^2$ and $L=\sum_{p\in S}(p-1)$. Expanding the square and summing the residue-class errors gives
$$
\sum_{A<a\le A+N} (W_S(a)-\mu)^2\le N\mu+3L^2+2L.
$$
For primes up to $Y$, $L\le Y^2$, so $L^2\le N$. To bound the mean from below we use the notebook’s elementary prime harmonic estimate. For the upper bound, weight each squarefree divisor of the primorial by its reciprocal. The weighted mean of its logarithm is at most $2\log Y$, by the factorization of $Y!$. At least half the weight therefore comes from divisors at most $Y^4$, whose total weight is bounded by the harmonic sum. Taking logarithms bounds $\mu\le\log\log Y+\log12$. [Lower harmonic estimate](../../arxiv/2211.10788/HosoyaPrimeHarmonicBounds.lean)

Writing $K_0=3+\log4+\log12$, we obtain $|\mu-\log\log N|\le K_0$ for $N\ge16$. The displayed exceptional fraction holds when $\log\log N\ge K_0+5$ and $\varepsilon\log\log N\ge2K_0$. It follows by applying the second-moment bound at distance $\varepsilon\log\log N/2$ from the mean.

## Lean replay

The declarations `WieferichPrime.BaseDensity.exception_bound`, `.normal_order`, and `.scarce_uniform` give the finite, limiting, and upper Banach density statements. The declaration `.pointwise_iff` compares bounded finite witness sets with the literal pinned type of `WieferichPrime.infinite_isWieferichPrimeBase`.

Independent Lean 4.33.1 elaboration and exact-name kernel replay checked 15 objects and 34 named axiom reports at the pinned revision. The reports use only `propext`, `Classical.choice`, and `Quot.sound`.

With `runner` the absolute path to this notebook’s `scripts/replay-research`, run the following in the pinned Formal Conjectures checkout.

```sh
lake env python3 "$runner" WieferichUniformScarcity
```
