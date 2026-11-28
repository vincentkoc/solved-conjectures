# Green 33 · a parity criterion on the quotient

Green 33 is equivalent to the existence of cyclic sets $B\subseteq\mathbb Z/m$ along $m\to\infty$, with $|B|/\sqrt m\to2$, such that one can retain $m-o(m)$ residues satisfying the following two conditions.

1. Each retained residue $c$ has **exactly two** representations as an unordered pair of distinct elements of $B$.
2. In any subfamily of the retained residues in which each label of $B$ occurs an even number of times across the pairs, the sum of the prescribed bits below is even.

For a pair $\{a,b\}$, write $\kappa(a,b)=\lfloor(\bar a+\bar b)/m\rfloor$, where bars denote representatives in $[0,m)$. When the two pairs for $c$ are $\{a,b\}$ and $\{u,v\}$, its prescribed bit is $1+\kappa(a,b)+\kappa(u,v)$ in $\mathbb F_2$. Both pairs, all four labels and the bit are determined by $B$ and $c$. The criterion leaves open whether such a sequence exists. [Endpoint theorem](Green33ForcedParityCriterion.lean) · [Pair counts and tests](Green33ForcedPairCensus.lean) · [Pinned ordinary Green 33 proposition](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean)

## Why the parity test works

A section chooses one lift $\bar a+mf(a)\pmod{2m}$ per label, with $f(a)\in\mathbb F_2$. Two different strict pairs for the same residue have disjoint labels by cancellation. Their lifts hit both points above $c$ exactly when
$$
 f(a)+f(b)+f(u)+f(v)=1+\kappa(a,b)+\kappa(u,v).
$$
This formula also applies when $m$ is even. Linear duality over $\mathbb F_2$ gives simultaneous solvability precisely when every zero sum of incidence rows has zero sum of prescribed bits. On a residue with more than two strict pairs, one may first choose two witnessing pairs. At the critical size the pair budget allows us to discard the residues that require such choices. [Carry identity](Green33BinaryCarry.lean) · [Binary linear alternative](Green33FourLabelParity.lean) · [Finite equivalence for chosen pairs](Green33ConsistentLiftRows.lean)

Let $k=|B|$. If $m-e$ residues pass the two conditions, some section lift misses at most $2e$ **strict** physical sums in $\mathbb Z/(2m)$. Conversely, a section lift missing $h$ strict sums gives a passing family with
$$
 e+2m\ \le\ \binom{k}{2}+3h.
$$
Indeed, the number of incomplete fibres is at most $h$. Each complete fibre uses at least two pairs, and each complete fibre with more than two uses at least one further pair. The total is $\binom{k}{2}$. [Finite loss in both directions](Green33ForcedParityCriterion.lean) · [Fibre counts and trimming](Green33ConsistentLiftBounds.lean)

In the forward implication, Green 33 supplies critical strict bases at even orders. Discarding points in nonsingleton projection fibres costs $o(\sqrt m)$ points and creates only $o(m)$ strict holes. The retained size is $(2+o(1))\sqrt m$, so the finite inequality discards only $o(m)$ rows. Conversely a passing family of that density gives an approximate strict basis in order $2m$ of normalized size tending to $\sqrt2$. The notebook's approximate-cover theorem recovers the pinned ordinary proposition, which permits repeated summands and requires full coverage infinitely often. [Limit with chosen pairs](Green33QuotientParityEndpoint.lean) · [Divisibility reduction](Green33DivisibleOrder.lean) · [Approximate-cover theorem](Green33ApproximateCovers.lean)

## A finite obstruction

The set $\{0,1,2,3,4,6,9,10,14\}$ in $\mathbb Z/16$ has at least two strict pairs in every row. Yet every section into $\mathbb Z/32$ misses an **ordinary** sum. The lifted differences along $1\to2$, $3\to4$ and $9\to10$ have only two possible values. Two differences coincide, so the corresponding crossed pairs lift to the same sum. The three potential collision rows are $5,11,13$, with exactly the crossed pairs as ordinary representations. The general packing estimate gives at least one distinct missing sum per triangle when their row sets are disjoint. [Triangle, packing and checked example](Green33BinaryCrossingTrades.lean)

A separate enumeration for $1\le m\le10$ compared all 36,376 subfamilies of regular equations from 2,046 quotient sets against binary elimination. Across 88,572 section lifts it checked the individual equations against direct strict-sum enumeration and both finite loss bounds. For the 16-element modulus above, complete enumeration of the 512 sections gives maxima of 30 ordinary and 28 strict sums out of 32. The Lean example proves the ordinary obstruction directly.

## Sources and replay

Green states the asymptotic cyclic basis problem. Haanpää studies finite strict sum covers, and Fitch and Jamison study cyclic sum covers. The duplicate check covered the DeepMind issue and statement PR, Left to Solve, Open Math Agents and the personal notebook. It found no matching Lean parity criterion. [Green, problem 33](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.33) · [Haanpää](https://cs.uwaterloo.ca/journals/JIS/VOL7/Haanpaa/haanpaa.pdf) · [Fitch and Jamison](https://www.math.uaa.alaska.edu/~afmaf/professional/2sums.pdf) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1589) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/3613) · [Left to Solve](https://lefttosolve.com/api/problems/Green33.green_33) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents/issues?q=%22Green33%22+%22parity%22)

Replay `Green33ForcedParityCriterion Green33BinaryCrossingTrades` with the notebook runner. A fresh Lean 4.33.1 build and independent kernel replay checked all 35 notebook modules in both import closures. Both literal equivalences and all 52 public declarations in the eight new modules used only subsets of `propext`, `Classical.choice` and `Quot.sound`. The literal comparison uses the exact positive order, frequency quantifier, ordinary pointwise sum and absolute error at DeepMind revision `f606af160664c5a10952e9a957b100a1cd45bbeb`. Codex assisted with the formalization. [Replay instructions](../README.md#replay)
