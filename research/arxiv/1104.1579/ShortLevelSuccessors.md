# Prime-or-semiprime Cunningham successors at level eleven twentieths

Let $E(x,d)$ be the prime-counting discrepancy in the pinned Elliott–Halberstam declaration. Suppose that for some $\theta>171/311$ and $C>0$,
\[
\sum_{1\le d\le x^\theta}E(x,d)\le Cx/(\log x)^3
\]
for every natural $x>2$. There is a constant $c>0$ such that, for all sufficiently large integers $X$, each of the two Cunningham iterations has at least $cX/(\log X)^2$ prime seeds $p\le X$ with the following properties. Its first successor is prime or a product of two primes counted with multiplicity. Each prime factor $q$ of that successor satisfies $X\le q^7$. Its second successor is composite and divisible by $5$. The hypothesis at $\theta=11/20$ suffices since $11/20-171/311=1/6220$. [Count at a fixed level](CunninghamShortLevelSuccessors.lean.in) · [Prime discrepancy](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/ElliottHalberstamConjecture.lean)

The external Chen theorem counts complements of a fixed even integer $N$. The equation $N-p=2p\pm1$ fixes $p$ for each sign, so that specialization cannot supply an affine count as $p$ varies. The proof reuses its calibrated Rosser estimates. [Chen key inequality](https://github.com/lixiang90/chen_theorem/blob/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/ChenTheorem/Main/KeyInequality.lean)

The count uses the earlier notebook predicate `semiprimeStop` and weakens its required level from $\theta>4/7$. The prime seed follows the upstream `firstKindTerm` or `secondKindTerm` recurrence. A semiprime successor can already terminate its prime chain at length one. The unconditional exact-length infinitude declarations remain open. Almost primes among linear polynomials at prime arguments are a classical sieve problem. [Earlier level theorem](https://github.com/vincentkoc/solved-conjectures/pull/943) · [Canonical iterations](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean) · [Kao, *Almost-prime polynomials at prime arguments*](https://doi.org/10.1016/j.jnt.2017.08.011)

At sample size $x=h^{2799}$, remove prime divisors below $h^{400}$. A prime factor in $[h^i,h^{i+1})$, $400\le i<1370$, incurs charge $1370-i$. Three factors incur total charge at least $3\cdot1370-2799=1311$, with repeated marked primes handled by the square-divisor bound. The lower sieve uses $D=h^{1538}$. In the band for $i$ put $j=1538-i$ and $r=\min(400,\lfloor j/2\rfloor)$. Relax the cutoff for that upper estimate to $h^r$. The ratio of its local sieve product to the original product tends to $400/r$. Multiplication by the upper Rosser coefficient at $j/r$ then gives the same coefficient proportional to $400/j$ even for $j<400$. All required progression moduli are bounded by $5h^{1539}$, which is eventually at most $x^\theta$. [Variable sieve cutoff](CunninghamVariableSieveCutoff.lean.in) · [Band estimates](CunninghamShortLevelBandEstimates.lean.in)

The positive margin reduces to
\[
\sum_{i=400}^{1369}\frac{1370-i}{1538-i}\log\frac{i+1}{i}
<\frac{1311}{1538}\log\frac{569}{200}.
\]
The proof bounds each logarithm by $1/i$, rounds each resulting summand upward on a grid of size $10^{-8}$, and checks the finite integer sum in the kernel. Three terms of the odd-power expansion at $369/769$ give a lower bound for the logarithm on the right. The strict margin survives the finitely many Rosser and prime-band approximation errors. The relation $2799+1=7\cdot400$ gives the stated roughness when passing from powers of $h$ to arbitrary $X$. [Numerical certificate](CunninghamShortLevelMargin.lean) · [Positive signal](CunninghamShortLevelSignal.lean.in)

## Replay

Set `CHEN_FORMAL` to the formal subdirectory at the pinned ChenTheorem revision. [External source](https://github.com/lixiang90/chen_theorem/tree/11dcca8fc3ab340358503278c46d72aef072a6e7/formal) · [Replay driver](replay-four-factor-stops)

~~~sh
export CHEN_FORMAL
runner="$PWD/research/arxiv/1104.1579/replay-four-factor-stops"
(cd "$FC" && lake env python3 "$runner" CunninghamShortLevelSuccessors)
~~~

Lean 4.33.1 independently rebuilt and kernel-replayed 71 notebook modules, including the earlier three- and four-factor counts. The replay printed 249 axiom reports covering all 91 names in the declaration audit. Five reports were axiom-free. The remaining reports used only `propext`, `Classical.choice`, and `Quot.sound`. The 284 compiler-resolved Formal Conjectures sources matched their pinned Git blobs. The 360 external Chen modules used the source, object and kernel-replay receipts from the calibrated sieve build. The prime-counting discrepancy and the two recurrences are the upstream definitions. The live canonical source matched the pin. The related DeepMind entries and Left to Solve reductions concern the original exact-chain questions. The Open Math Agents search returned no matching distribution-level count. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents)

Codex assisted with the formalization.
