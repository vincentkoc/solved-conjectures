# The second-order term in the Cunningham singular series

Let $B_k$ be the common Bateman–Horn Euler product for the first $k$ terms of either Cunningham recurrence. For an odd prime $p$, write $d_p=\operatorname{ord}_p(2)$ and put

$$
\theta_2(k)=\sum_{2<p\le k,\ d_p=p-1}\log p,\qquad
D_k=\sum_{k<p\le k^2}\frac{k-\min(k,d_p)}{kp}.
$$

Both sums run over primes. As $k\to\infty$, unconditionally,

$$
\frac{\log B_k}{k}-\log\log k
 =\gamma-\frac{\theta_2(k)}{k}+D_k+o(1).
$$

The earlier bound gave $\log B_k=k\log\log k+O(k)$. The formula identifies which primes contribute on the remaining scale. It concerns the Euler product itself. Jones asks for infinitely many prime prefixes followed immediately by a composite term. Counting such seeds from this constant still requires a prime-values input. The affine forms agree with the upstream recurrences on positive seeds. Reflection gives identical prefix products for both kinds. [Expansion](CunninghamSeriesMertensCorrection.lean.in) · [Earlier growth bounds](CunninghamSingularSeriesGrowth.lean) · [Forms and canonical comparison](CunninghamBatemanHorn.lean) · [Pinned exact-length predicates](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean) · [Jones](https://arxiv.org/abs/1104.1579) · [Kanado on Caldwell’s fixed-length asymptotic](https://arxiv.org/abs/2205.07650)

## Which order estimates suffice

Set $E_k=\sum_{k<p\le k^2,\ d_p<k}1/p$. The normalized deficit $D_k$ tends to zero **if and only if** $E_k$ does. The proof bounds $E_k$ by $\pi(2k)/k+2D_{2k}$. Every exceptional prime above $2k$ contributes at least half its reciprocal at the doubled length. In particular, if $\theta_2(k)/k\to\delta$, then $\log B_k/k-\log\log k\to\gamma-\delta$ exactly when $E_k\to0$. The weighted primitive-root density alone leaves this last condition open. [Reciprocal criterion](CunninghamSeriesExceptionalBand.lean)

One sufficient condition is tightness of the residual index $(p-1)/d_p$ in ordinary prime counts. For every $\varepsilon>0$, require some fixed $R$ such that, for all large $x$, the number of odd primes $p\le x$ with $R d_p<p-1$ is at most $\varepsilon x/\log x$. Fixed-index primes with $d_p<k$ lie below $(R+1)k$ unless they belong to this tail. Their reciprocal mass above $k$ tends to zero. On the remaining square band, dyadic summation bounds the tail mass by $4\varepsilon/\log 2$. This sufficient condition and the weighted density are explicit hypotheses of the limiting-constant corollary. [Uniform dyadic estimate](CunninghamSeriesIndexTailBound.lean) · [Index tightness](CunninghamSeriesIndexTightness.lean)

## Proof of the expansion

For $p\le k$ a primitive root contributes $-\log p$ to the logarithm of the numerator. A proper order divides $p-1$ and is at most $(p-1)/2$, so its numerator costs at most $\log 2$. The total error here is $O(\pi(k))$. For $k<p\le2k$, the singularity $-\log(1-k/p)$ sums to at most $6\sqrt{2k\,\pi(2k)}$. For $p>2k$, subtracting the linear term leaves an error bounded by $4(k/p)^2$. The product of the Mersenne numbers $2^j-1$ for $j\le k$ bounds the total logarithmic weight of primes of order below $k$. It makes the discarded linear tail above $k^2$ at most $k\log 2/\log k$. Finally, Mertens’ third theorem gives the Euler mass $\log\log k+\gamma+o(1)$. [Local order calculation](CunninghamSeriesOrderTerms.lean) · [Near-prime estimate](CunninghamSeriesNearPrimes.lean) · [Mersenne bound](CunninghamSeriesExceptionalMass.lean) · [Uniform truncation](CunninghamSeriesFiniteExpansion.lean) · [Passage to the limit](CunninghamSeriesOrderExpansion.lean) · [Pinned Mertens theorem](https://github.com/KitaKen1/simultaneous-primitive-roots/blob/bb3b4fff6bb0210a0f94fc535bf9adbf46ecc55a/lean/vendor/PrimeNumberTheoremAnd/Erdos970/MertensClassical.lean)

## Verification

A finite-product check used all primes through 1,200,000 at lengths $8,32,128,512,1024$. After subtracting the exact truncated Euler mass and both order terms, the normalized residuals were approximately $-0.335,-0.205,-0.182,-0.136,-0.115$. The limit follows from the uniform proof above.

Lean 4.33.1 rebuilt 14 notebook proof modules and a separate audit module from frozen sources. All 15 passed independent kernel replay. The 74 axiom reports covered 28 new named theorems and the external Mertens theorem, using only `propext`, `Classical.choice` and `Quot.sound`. The compiler resolved 283 Formal Conjectures sources, including the umbrella modules. They matched `f606af160664c5a10952e9a957b100a1cd45bbeb` with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Both Mertens source files in the pinned port were separately hash-checked, compiled and kernel-replayed.

The live DeepMind file matched the pinned Cunningham source (Git blob `8382591fd9ff1deabdb3cede17fc00dfcb2e73e3`). The three DeepMind threads concern the conjecture statements. The three Cunningham entries in the Left to Solve solved feed and the associated Open Math Agents threads concern exact-length reductions. The notebook’s paired singular-series averages treat a different parameter. Searches for the order deficit, second-order correction and Mertens expansion found no matching formalization. [DeepMind filing](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [DeepMind PR 4765](https://github.com/google-deepmind/formal-conjectures/pull/4765) · [DeepMind PR 4770](https://github.com/google-deepmind/formal-conjectures/pull/4770) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind) · [Open Math Agents reduction](https://github.com/lefttosolve2/open-math-agents/pull/25441) · [Paired constants](https://github.com/vincentkoc/solved-conjectures/pull/447) · [Mesoscopic pairs](https://github.com/vincentkoc/solved-conjectures/pull/452)

In the pinned environment, run the following from the notebook root. The runner fetches two hash-checked sources from the pinned port. Its optional `--archive FILE` reads the same sources from a local archive. [Replay script](replay-cunningham-order-expansion)

~~~sh
runner="$PWD/research/arxiv/1104.1579/replay-cunningham-order-expansion"
(cd "$FC" && lake env python3 "$runner")
~~~

Codex assisted with the formalization.