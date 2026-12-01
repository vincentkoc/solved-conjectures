# Finite certificates for Erdős 349

Erdős and Graham ask for the positive real pairs $(t,r)$ for which all sufficiently large integers are finite sums of terms of $\lfloor tr^n\rfloor$. On $t>0$ and $1<r<2$, a pair is good exactly when one prefix passes the finite test below. For rational $t,r$ the search uses exact rational and integer arithmetic and terminates on every good pair. Finding a parameter description of the full good locus remains open. [Erdős problem 349](https://www.erdosproblems.com/349) · [Graham's paper](https://doi.org/10.4064/aa-10-1-63-70)

The pinned DeepMind predicate `Erdos349.IsGoodPair` starts at exponent zero and takes a set of values. Graham starts at exponent one and permits each index once, including indices with equal values. The reduction has a separate theorem and executable rational test for each convention. [Pinned declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/349.lean) · [Convention report and examples](https://github.com/google-deepmind/formal-conjectures/issues/6541) · [Indexed formulation](https://github.com/google-deepmind/formal-conjectures/pull/8102)

## The test

Put $c=t$ for the pinned predicate and $c=tr$ for the indexed question. Set $x_i=cr^i$ and $a_i=\lfloor x_i\rfloor$ for $i\ge0$. In the first convention take the subset sums $P_j$ of the distinct values in $a_0,\ldots,a_j$. In the second take the subset sums of those $j+1$ indexed terms.

At depth $j$, require $(r-1)x_j\ge3$ and $(2-r)x_j\ge3$. Accept if some $T\in P_j$ satisfies
\[
  \{T,\ldots,T+a_{j+1}-1\}\subseteq P_j .
\]
This involves $j+2$ terms and finitely many candidate starts. A pair is good if and only if some depth accepts. The tests `valueTest` and `indexTest` compute this predicate for rational inputs. A failed depth leaves later depths available. [Real equivalences](Erdos349FloorParameterReduction.lean) · [Rational search and examples](Erdos349RationalPrefixSearch.lean)

For sufficiency, the two margins increase with $j$. Thereafter terms are fresh in both conventions and $a_{i+1}\le2a_i$. Adjoining the next term places a translate of the represented interval immediately after it. Induction and $a_i\to\infty$ give all integers from $T$ onward.

For necessity, take a completeness threshold $T$. Eventually $T+a_j\le a_{j+1}$ and $T+a_{j+1}\le2a_j$, and $a_j$ is fresh. A represented $m<a_{j+1}$ uses only terms through $j$, because all weights are nonnegative and nondecreasing. For $a_{j+1}\le m<T+a_{j+1}$, the number $m-a_j$ is at least $T$ and less than $a_j$. Its representation uses earlier terms and can be extended by $a_j$. This proves the required prefix window. [Integer interval argument](Erdos349FinitePrefixIntervals.lean) · [Growth and rounding estimates](Erdos349GeometricCertificate.lean)

## Precedents and verification

The corresponding DeepMind single-gap criterion concerns representation of every positive integer. Here the finite certificate detects representation of every sufficiently large integer and allows gaps below the threshold. [DeepMind entire-completeness comparison](https://github.com/google-deepmind/formal-conjectures/pull/4235)

Van Doorn's Lemma 5 gives the sufficient prefix-window argument for $t\ge1$ and $1<r<\varphi$. His finite computations also certify parameter ranges. Geneson's Theorem 2 gives a stronger central interval for complete positive indexed sequences under a diverging prefix-sum surplus, which implies the necessary window in this geometric setting after dropping zeros. The proof here directly supplies finite scalar guards, handles duplicate labels under both formulations, and turns the equivalences into rational searches. Graham's classification for $0<t<1$ and the parameter bands treated by van Doorn are earlier results. [Van Doorn, §§2–4](https://arxiv.org/html/2602.23394v1) · [Geneson, Theorem 2](https://arxiv.org/abs/2609.25107)

For $(180/289,17/10)$ the indexed search accepts at $j=5$, representing $0$ through $24$ before the next term $25$. Both initial copies of $1$ are available. For $(5/4,5/3)$ the value-set search accepts at $j=4$, representing $0$ through $15$ before $16$. Lean proves both Boolean equalities by kernel reduction. An independent comparison of direct subset enumeration with a bitset implementation agreed on 8,640 rational prefixes. [Upstream repeated-value example](https://github.com/google-deepmind/formal-conjectures/issues/6541) · [Kernel-reduced examples](Erdos349RationalPrefixSearch.lean)

Lean 4.33.1 replayed the four notebook modules and the original pinned host module in separate kernel runs. The 54 named reports for the notebook modules use only `propext`, `Classical.choice` and `Quot.sound`. The host comparison unfolds the actual question's parameter set on the open strip. It also checks the original indexed predicate directly. The replay reused 281 qualified host sources and 1,405 matching object parts. The exact source, object, import and report receipt has SHA-256 `c16a307f88e56c11ba2dfebf5a50e57ef391da11c4316434aafe04593709cfe7`.

```sh
(cd "$FC" && lake env python3 "$runner" Erdos349RationalPrefixSearch)
```
