# The logarithmic endpoint for complete factorial Farey windows

Give each integer $p$ a prescribed budget $B(p)\in\mathbb N$ with $B(p)\to\infty$. It may grow arbitrarily slowly and need not be monotone. For every sufficiently large prime in an ordinary relative-density-one set, there is an explicit subset $I_p\subseteq[1,p)$ such that
\[
 |I_p|\ \ge\ \frac{(p/\log p)^{2/5}}{2304\,B(p)},\qquad
 \frac{|\{i!\bmod p:i\in I_p\}|}{|I_p|}\ \longrightarrow\ 1
\]
along these primes. The set of primes can depend on $B$. Each index set is determined by $p$ and $B(p)$ before the prime is tested for collisions. [Arbitrary schedules and size](Erdos478ArbitrarilySlowFareyEndpoint.lean) · [image ratio and concrete schedule](Erdos478LogarithmicFareyDensityOne.lean)

One choice is $B(p)=1+\lfloor\log_2\lfloor\log_2 p\rfloor\rfloor$. Thus the denominator after $(p/\log p)^{2/5}$ may be as small as a double logarithm, or any slower divergent integer schedule. This reaches the exponent $2/5$ with an explicit logarithmic loss. The earlier bound held at each fixed exponent $2/5-\varepsilon$. [Double-logarithmic specialization](Erdos478LogarithmicFareyDensityOne.lean) · [previous power bound](https://github.com/vincentkoc/solved-conjectures/pull/560)

## The prescribed indices

Put $Y=p/\log p$ and
\[
 k=\left\lfloor\log_4\min\{B(p),\lfloor Y^{1/10}\rfloor\}\right\rfloor,\quad
 Q=\lfloor Y^{1/10}/2^k\rfloor,\quad H=\lfloor Y^{1/5}\rfloor.
\]
These formulas apply at all sufficiently large $p$. Take **every** reduced fraction $m/q$ with $2\le q\le Q$ and $1\le m<q$. Include all integer indices from $\lfloor mp/q\rfloor$ through $\lfloor mp/q\rfloor+H$, inclusive. The intervals are disjoint. Their union has size $(H+1)\sum_{q=2}^Q\varphi(q)$. At a good prime its missing factorial-image share is at most $3/4^k+1/\sqrt{8^k}$. A prime may have collisions and still satisfy this estimate. [Pointwise theorem](Erdos478CriticalFactorialWindowImages.lean) · [direct comparison with the host’s factorial image](Erdos478ClippedFareyImageArea.lean)

## Simultaneous control of the finer scales

For any cutoff $K(p)\to\infty$, the same good prime works for **every** level $k\ge K(p)$ with $Y^{1/10}/2^k\ge8$. The choice displayed above applies this statement with $K(p)=k(p)$. To see why the uniformity is affordable, let $W_p(Q,H)$ be the earlier weighted sum of prime valuations of nonzero quotient determinants. A level fails the prime test if $8^k W_p(Q,H)\ge1$ with both cutoffs positive. For primes $\sqrt X\le p\le X$, one has $Y\le2X/\log X$. At this common upper scale the level-$k$ weighted cost is at most $144X\,2^{-k}$. The factor $2^{-k}$ comes from the fourth power of the denominator cutoff against the factor $8^k$ in the test. The factor $1/\log X$ in the scale pays for the logarithm of the determinant heights. [Valuation estimates](Erdos478WeightedAnchorBudget.lean) · [critical scale estimate](Erdos478CriticalLogarithmicScales.lean)

Assign each exceptional prime just one failing level. Their counts sum over disjoint sets of primes. With $m_X=\min_{j\ge\lfloor\sqrt X\rfloor}K(j)$, the geometric tail gives the following ordinary count whenever $X\ge2$ and $\log X\ge2$.
\[
 \#\{p\le X:p\text{ prime and exceptional}\}
 \le \sqrt X+1+\frac{576X}{2^{m_X}\log X}.
\]
Since $m_X\to\infty$, the exceptional primes have relative density zero. This argument accommodates oscillating schedules and tests all finer levels at once. [Geometric tail](Erdos478DyadicPrimeWindowTail.lean) · [maximal cost](Erdos478MaximalDyadicFactorialCost.lean) · [ordinary prime count and density](Erdos478CriticalFareyPrimeDensity.lean)

## Scope and comparison

The pinned host asks for the limit of the full factorial-image cardinality divided by $p$ over all primes. These theorems use the same integer inputs and reduction modulo $p$ on a smaller, prescribed set. They establish near-injectivity on those sets. The host limit $1-1/e$ remains open. Grebennikov, Sagdeev, Semchankau and Vasilevskii prove a larger lower bound for the full image and bounds in long individual intervals. The notebook’s contribution here is the density-one result for complete, short rationally placed intervals and its control over all finer scales. Historical priority is unestablished. [Pinned conjecture](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/478.lean) · [Grebennikov et al.](https://doi.org/10.4171/RMI/1422) · [Left to Solve](https://www.lefttosolve.com/p/Erdos478.erdos_478) · [DeepMind formalization](https://github.com/google-deepmind/formal-conjectures/pull/4078)

In a small finite check, $p=101$, $Q=3$, $H=2$ give nine indices and eight factorial residues. The indices 34 and 69 both give 94. These fixed cutoffs illustrate the distinction between the input count and the image count. The endpoint theorem separately defines its own cutoffs and large-prime hypotheses.

Nine new modules compiled twice on Lean 4.33.1 with warnings treated as errors and byte-identical objects. The exact-name kernel replay covers 74 notebook modules. All 38 public declarations passed the axiom audit, with one axiom-free and the rest using only a subset of `propext`, `Classical.choice` and `Quot.sound`. The host comparison checked 19 signatures and cases, including the nine-index, eight-image example above. From the pinned Lake environment, run the [notebook replay script](../../../scripts/replay-research) with entry module `Erdos478LogarithmicFareyDensityOne`.
