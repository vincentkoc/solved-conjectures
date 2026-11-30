# Counting composite Lehmer witnesses

Write $L(X)$ for the number of composite integers $1<n\le X$ for which $\varphi(n)\mid n-1$. For each integer $X$ with $1<\log X$, `LehmerTotient.WitnessCounts.original_count` proves
\[
L(X)\le (6+4e)\sqrt{7X\log X/\log\log X}.
\]
For $1\le K\le X$, `uniform_count` bounds the number of these witnesses with at most $K$ distinct prime factors by $(6+4e)\sqrt{KX}$. The comparison `original_type` identifies existence of a witness with the pinned declaration. The theorem `mem_originalWitnesses` checks the original primality predicate and divisibility condition for each counted integer. Existence remains open. [Pinned Lehmer totient problem](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/LehmerTotient.lean)

## Divisors at each scale

For a composite witness $n$, write $n=k\varphi(n)+1$ with $k\ge2$. The equation forces $n$ to be squarefree. If $n=dm$ with $m>1$, then $k\varphi(d)\ge d+1$. Counting the nonunits modulo $m$ gives $m-\varphi(m)\le m\,\omega(m)/P^-(m)$, where $P^-(m)$ is the smallest prime factor of $m$. The two estimates imply $P^-(m)\le (d+1)\omega(m)$.

Adjoin the prime factors of $n$ in increasing order. The preceding inequality shows that for every real $1\le y\le n$ some divisor $d$ satisfies $d\le y\le 2\omega(n)d$. For each $d\mid n$, the witness satisfies $n\equiv 0\pmod d$ and $n\equiv 1\pmod{\varphi(d)}$. These congruences determine a single residue class modulo $d\varphi(d)$ whenever a witness exists. This use of divisors near a prescribed scale follows Pomerance’s counting method. [Pomerance, *On composite n for which φ(n) divides n−1, II*](https://doi.org/10.2140/pjm.1977.69.177)

The proof establishes $\sum_{d\le Y}d/\varphi(d)\le eY$ from a finite expansion over squarefree prime products. Dyadic summation then bounds $\sum_{Y\le d\le Z}1/(d\varphi(d))$ by $4e/Y$. Splitting off the small witnesses and counting the remaining congruence classes gives at most $(2K+1)Y+4eX/Y$ witnesses for each positive integral cutoff $Y$. Taking $Y$ near $\sqrt{X/K}$ proves the uniform estimate. Finally $\omega(n)\le6\log X/\log\log X$ for $1\le n\le X$ supplies the unrestricted count.

## Prior results

Pomerance obtained the upper bound $O(\sqrt X(\log X)^{3/4})$. Z. Shan obtained $O(\sqrt{X\log X/\log\log X})$ in 1985. The unrestricted formal bound above has Shan’s order. Luca and Pomerance later proved the stronger $\sqrt X/(\log X)^{1/2+o(1)}$ bound. Their introduction identifies Shan’s paper as reference 9. [Luca and Pomerance, introduction and Theorem 1](https://math.dartmouth.edu/~carlp/Lehmer0.5.pdf)

## Replay

The independent Lean 4.33.1 build used the pinned Lehmer and Lemoine statements, the two notebook modules supplying the prime-divisor mean, and the nine local modules. Each of the 13 compiled objects passed a separate kernel replay. The 22 named axiom reports, including 18 local reports, use only `propext`, `Classical.choice` and `Quot.sound`. The imported prime-divisor mean was checked against its signed source. [Lemoine proof](https://github.com/vincentkoc/solved-conjectures/pull/1044)

From the notebook root, set `runner="$PWD/scripts/replay-research"`. With `FC` pointing to the pinned Formal Conjectures checkout, run:

```sh
(cd "$FC" && lake env python3 "$runner" LehmerTotientOriginalCount)
```
