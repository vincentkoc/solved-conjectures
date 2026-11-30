# Counting balanced primes of every fixed order

Write $p_n$ for the $n$th prime, starting with $p_0=2$. An index $n\ge k$ is balanced of order $k$ when the mean of the $k$ primes on each side, taken together, is $p_n$. For every fixed $k>0$, the number $A_k(N)$ of such indices $n<N$ satisfies
\[
 A_k(N)\ll_k \frac{N(1+\log\log N)^{2k+1}}{(\log N)^{1/(2k)}}.
\]
In particular these indices have density zero. For their central prime values there is a stronger summability conclusion. For every $0\le\beta<1/(2k)$,
\[
 \sum_{\substack{p\ \text{central prime}\\\text{balanced of order }k}}
 \frac{(\log p)^\beta}{p}<\infty.
\]
Whether the set is infinite remains open. [Pinned questions](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/BalancedPrimes.lean) · [Index rate](BalancedPrimeOrderFrequency.lean) · [Weighted reciprocal sums](BalancedPrimeReciprocalSums.lean)

## Counting the windows

Translate the first of $2k+1$ consecutive primes to zero. The balance equation determines the last displacement from the $2k-1$ interior displacements. Consequently at most $(H+1)^{2k-1}$ balanced shapes have diameter at most $H$. The sum of the diameters of windows whose last prime is at most $X$ is at most $2kX$, since each individual gap occurs at most $2k$ times. The number of windows of diameter at least $H$ is therefore at most $2kX/H$. [Determined endpoint](BalancedPrimeWindowEndpoints.lean) · [Shape count](BalancedPrimeWindowShapes.lean) · [Long windows](BalancedPrimeLongWindows.lean)

For any injective shape of diameter at most $H$, every sieving prime above $\max(H,2(2k+1))$ forbids exactly $2k+1$ distinct residues of the first prime. The finite Selberg sieve bounds the number of admissible starts with a saving of $(\log X)^{2k+1}$. Omitting the small sieving primes costs $O_k((1+\log H)^{2k+1})$ by the Mertens product bound. Take $H=\lceil(\log X)^{1+1/(2k)}\rceil$. Both the shape count and the long-window estimate now save $(\log X)^{1+1/(2k)}$ over $X$, up to the stated iterated logarithm. The estimate applies to every prime-size cutoff. Mathlib’s elementary Chebyshev inequality transfers it to index space. Dyadic summation gives the weighted reciprocal series. [Finite sieve](BalancedPrimeShapeSieve.lean) · [Original finite count](BalancedPrimeFiniteCount.lean) · [Prime-value counts](BalancedPrimeValueCounts.lean) · [Index transfer](BalancedPrimeIndexCutoff.lean)

## Scope and prior work

At order one, Erdős observed that Brun’s sieve gives density zero to equal gaps in any fixed block of consecutive primes. The frequency estimate above applies to the full higher-order balance equation, which permits unequal gaps. For the separate first-order DeepMind declaration, the midpoint uses natural-number division. Apart from the initial index, the two endpoint primes are odd and a prime midpoint must be the unique intervening prime. The Lean proof also gives density zero for that literal rounded-midpoint predicate. [Erdős, §5](https://users.renyi.hu/~p_erdos/1985-17.pdf) · [Rounded midpoints](BalancedPrimeRoundedMidpoints.lean)

The OMA reductions toward infinitude use admissible tuples or a count of equally spaced prime triples of gap six. The present estimates are unconditional upper bounds and permit finite as well as infinite sets. The sieve specializes the notebook’s finite residue estimate and its elementary Stern Mertens bound. [Arbitrary-order reduction](https://github.com/lefttosolve2/open-math-agents/pull/116201) · [Admissible-pattern construction](https://github.com/lefttosolve2/open-math-agents/pull/133786) · [Gap-six reduction](https://github.com/lefttosolve2/open-math-agents/pull/7264) · [Finite residue sieve](../../arxiv/1104.1579/CunninghamSelbergSieve.lean)

The declarations are in `BalancedPrimes.WindowCount`. The theorems `original_type` and `midpoint_type` compare both pinned declarations by type. Run the [notebook replay](../../../scripts/replay-research) on `BalancedPrimeReciprocalSums` and `BalancedPrimeRoundedMidpoints` using the pinned Lake environment.

Lean 4.33.1 independently rebuilt and kernel-replayed 26 objects. All 68 exact axiom reports used only standard Lean axioms. The replay includes the canonical module, both endpoint predicates and the weighted reciprocal-sum theorem.
