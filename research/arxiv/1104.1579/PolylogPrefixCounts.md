# Exceptional seed counts for long integer Cunningham chains

Let $P_\pm(\ell,N)$ count seeds $p\le N$ for which the first $\ell$ terms of the recurrence $q\mapsto 2q\pm1$ are prime. For each $B>1$ and $0<\delta<(B-1)/(4B)$, both signs satisfy
$$
 P_\pm(\ell,N)\le(N+1)^{1-\delta}
 \qquad\text{whenever}\qquad
 \ell\ge\lfloor (\log(N+1))^B\rfloor
$$
for all sufficiently large integers $N$. The same bound holds for the two pinned exact-length counts, which additionally require a nonprime next term. At $B=2$ one may take any $\delta<1/8$. At polynomial lengths $\ell\ge(N+1)^a$, any fixed $a>0$ gives the bound $(N+1)^{3/4+\varepsilon}$ for $0<\varepsilon<1/4$. The thresholds may depend on the displayed real parameters. [Polylogarithmic bound](CunninghamPolylogPrefixCounts.lean) · [Polynomial-length corollary](CunninghamPolynomialPrefixCounts.lean) · [Canonical exact-length predicates](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean)

Ford reported a first-kind estimate with a threshold $O((\log p)^{1-c})$ outside $O(x^{1-d})$ prime seeds, for suitable positive constants $c,d$. His reported length threshold is smaller. The present proof gives the displayed explicit family of saving exponents for both signs by a finite large sieve. The notebook's earlier unconditional growing-length theorem gives $4(N+1)e^{-k}$ for $N\ge(k+1)^{Ck}$ and a subpower saving at its logarithmic cutoff. Jones's two fixed-length infinitude assertions remain open. [Ford, Oberwolfach report, p. 687](https://publications.mfo.de/bitstream/handle/mfo/3058/OWR_2008_14.pdf) · [Earlier growing-length estimate](GrowingLength.md) · [Jones](https://arxiv.org/abs/1104.1579)

## Sieve proof

For a cutoff $k$ put $Z=16k^2$. A Chebyshev bound and the product of $2^i-1$ give a set $Q$ of odd primes $q\le Z$ at which the order of $2$ exceeds $k$, with $|Q|\log Z\ge k^2\log 2$. At each such prime the first $k$ terms forbid $k$ distinct seed residues. A prime prefix starting above $Z$ avoids every forbidden residue. Seeds at most $Z$ are counted separately because a prime term may equal the sieving prime. [Multiplicative-order band](CunninghamSquarefreeWaitingTime.lean) · [Exact local exclusions](CunninghamGrowingLength.lean)

Give each forbidden residue weight $-1$ and each other residue weight $w_q=k/(q-k)$. Its complete-period mean is zero and its mean square is $w_q$. Products over distinct subsets of $Q$ are orthogonal on the full product of the residue rings. Use every product with $r$ factors. On each surviving seed the sum of these products is at least $\binom{|Q|}{r}(k/Z)^r$. [Complete-period energy](CunninghamTensorSieveEnergy.lean) · [Fixed product size](CunninghamFixedOrderAmplifier.lean)

A function of period $d$ on a common cyclic group of order $M$ has a nonzero Fourier coefficient at $h$ only if $M\mid hd$. Every product period is at most $Z^r$, so distinct frequencies are separated by at least $Z^{-2r}$. The notebook's finite additive large sieve and cyclic Parseval bound the second moment over the seed interval. This uses the component periods even when $\prod_{q\in Q}q$ greatly exceeds $N$. [Cyclic spectrum](CunninghamCyclicSieveSpectrum.lean) · [Sampling inequality](CunninghamPeriodicLargeSieve.lean) · [Additive large sieve](../theta-sum/ThetaReciprocalLargeSieve.lean)

Set $t=\log(N+1)$, $k=\lfloor t^B\rfloor$, and $r=\lfloor t/(2\log Z)\rfloor$. Then $Z^{2r}\le N+1$. The finite sieve supplies a mass at least $(k\log 2/(32r\log Z))^r$ in the eventual range. Its logarithm exceeds $\delta t$ for every $\delta<(B-1)/(4B)$ eventually. Taking a slightly larger exponent inside this open interval absorbs the harmonic factor and the small seeds. [Finite chain estimate](CunninghamMovingOrderSieve.lean) · [Choice of parameters](CunninghamPolylogSieveMass.lean)

## Verification

An independent integer and rational computation checked the complete-period second moment for 30 choices of sign, prefix length and product size, with common periods up to 2,431. For 119,870 seed and prefix cases it checked the local residue exclusions against the actual terms. All 3,412 prime prefixes in that calculation survived every selected prime.

Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` rebuilt 36 proof modules and a separate named-audit module from frozen sources. All 37 passed independent kernel replay. The 188 axiom reports covered all 18 newly audited declarations and used only `propext`, `Classical.choice` and `Quot.sound`. All 284 compiler-resolved Formal Conjectures sources, including umbrella modules, matched `f606af160664c5a10952e9a957b100a1cd45bbeb`.

The live and pinned Cunningham source both had blob `8382591fd9ff1deabdb3cede17fc00dfcb2e73e3`. DeepMind returned its [statement issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) and [statement PR](https://github.com/google-deepmind/formal-conjectures/pull/4770). The 24,476-entry LTS registry returned three records for the fixed-length questions. [OMA 8945](https://github.com/lefttosolve2/open-math-agents/issues/8945) concerns the recurrence $2p+13$. In the personal notebook, [PR 150](https://github.com/vincentkoc/solved-conjectures/pull/150) treats growing-length counts and supplies the earlier comparison.

From the notebook root, set `FC` to the pinned Formal Conjectures checkout. [Replay environment](../../README.md#replay)

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" CunninghamPolynomialPrefixCounts)
~~~

Codex assisted with the formalization.
