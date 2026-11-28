# Frequently represented differences of clean Cunningham seeds

There is an absolute constant $\delta>0$ with the following property. Fix any nonnegative integer-valued radius $R(p)=o(\log p)$. For all sufficiently large $N$ and every integer $H$ with $6\log N\le H\le N$, at least $\delta H$ distinct gaps $1\le g\le H$ each have at least
$$
\frac{N}{36(\log N)^2}
$$
representations $g=q-p$ by primes $p<q\le N$. Both endpoints start exact singleton Cunningham chains of both kinds. Neither endpoint has a prime ancestor at any depth under either fixed-sign recurrence. The first $R(p)+1$ outgoing terms from $p$ are composite on both orbits, and the corresponding statement holds at $q$ with its own radius. The set of gaps can depend on $N,H,R$. The pairs can have intervening primes. The density constant is independent of $R$. The cutoff in $N$ can depend on $R$. [Theorems and canonical predicates at both endpoints](CunninghamPopularCleanDifferences.lean) · [Pinned upstream definitions](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean) · [Orbit isolation](OrbitIsolation.md)

More generally, fix $\eta>0$. For all sufficiently large $N$, the conclusion about the number of representations holds for *every* subset $A$ of the primes up to $N$ satisfying $|A|\log N\ge\eta N$. In this statement $4\log N/\eta\le H\le N$, at least $\delta(\eta)H$ gaps have many representations, and the threshold is $\eta^2N/(16\log^2 N)$. A representation has both endpoints in $A$. Chebyshev’s lower bound and the density-one clean-orbit theorem give the first statement for every $0<\eta<\log 2$. Taking $\eta=2/3$ gives the stated constants. All results here are unconditional. Jones’s infinitude questions for arbitrary exact chain lengths remain open. [General finite-set theorem](CunninghamPopularPrimeDifferences.lean) · [Jones](https://arxiv.org/abs/1104.1579)

## Proof

Let $r_A(g)$ count the $a\in A$ with $a+g\in A$. Cauchy–Schwarz on translated intervals gives
$$
 H|A|^2\le8N\sum_{1\le g\le H} r_A(g)
$$
when $4N\le H|A|$ and $0<H\le N$. These size conditions follow from the hypotheses on $A$ and $H$. Thus the *total* number of representations is large. To show that many *distinct* gaps contribute, one also needs an upper bound on the number of representations belonging to any small set of gaps. [Finite count](CunninghamPopularGapLower.lean) · [Earlier weighted pair average](MesoscopicExactPairs.md)

For a fixed gap $g$, sieving the two endpoints excludes the two residues $0,-g$ at each prime $p$. They coincide precisely when $p\mid g$. Discard those primes and the primes through 4, and apply the finite two-dimensional Selberg bound. The loss is an Euler product over the discarded primes. The existing product majorant bounds it by a constant times $1+\sum_{p\mid g}p^{-7/8}$. [Two-residue sieve](CunninghamPopularGapSieve.lean) · [Product majorant](CunninghamOrbitIsolation.lean)

If $I\subseteq[1,H]$, the number of multiples of $p$ in $I$ is at most both $|I|$ and $H/p$, hence at most $\sqrt{|I|H/p}$. Summing with the preceding weights costs at most $\sqrt{|I|H}\sum_{n\ge1} n^{-11/8}$. It follows that
$$
 \sum_{g\in I}r_A(g)(\log N)^2
 \le C N\bigl(|I|+\sqrt{|I|H}\bigr)
$$
with an absolute $C$. Apply this to the gaps above the representation threshold. The complement can supply at most half the required total. The upper bound now forces $|I|\ge\delta(\eta)H$. In the Lean declarations an index $i$ denotes the positive gap $i+1$. [Divisor sum](CunninghamPopularGapLoss.lean) · [Sparse-set estimate](CunninghamPopularGapCounts.lean)

Goldston, Pintz and Yıldırım studied the density of small consecutive prime gaps, and Chipeniuk and Hamel studied sumsets of positive-density subsets of primes. Here the quantity is the number of *different* positive differences with a prescribed representation count, with an application to the pinned Cunningham predicates. [Goldston, Pintz and Yıldırım](https://real.mtak.hu/10064/1/pintz.pdf) · [Chipeniuk and Hamel](https://arxiv.org/abs/0912.4910)

## Checks

As an independent example, take $R(p)=\lfloor\sqrt{\log p}\rfloor$ and $H=\lceil6\log N\rceil$. At $N=10^6$ there were 13,638 eligible prime seeds and 14,481 representations for $1\le g\le83$. Each of the 41 even gaps had at least 149 representations, above the rounded threshold of 146. At $N=10^5$ there were 1,195 seeds and 976 representations across the 35 even gaps up to 70. Of those, 23 met the rounded threshold of 21. Forward enumeration independently checked the inverse ancestor test at every prime up to 4,000.

The pinned Cunningham declaration matches the live upstream blob. DeepMind’s arXiv search returned the statement issue and two statement PRs. Searches for Cunningham prime differences, prime pairs and mesoscopic gaps found no matching DeepMind or Open Math Agents issue or PR. The 12,841 Left to Solve records included termination and single-seed results. These checks establish the scope of the formalization search. [Upstream issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind)

A fresh Lean 4.33.1 build and independent kernel replay checked 11 notebook modules. All 35 named axiom reports used only `propext`, `Classical.choice` and `Quot.sound`. The eight named theorems in the six new modules each have an axiom report. Run the focused notebook replay with `CunninghamPopularCleanDifferences`. [Replay instructions](../../README.md#replay)
