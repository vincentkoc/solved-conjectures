# Green 33 · robust coverage at bounded kernel order

Let $\pi:H\twoheadrightarrow\mathbb Z/m$ have kernel order $K$, and independently translate each quotient layer of $T\subseteq H$ by a uniform kernel element. Write $\mu$ for the expected fraction of $H$ covered by the shifted ordinary sumset. Suppose $m\to\infty$, $K$ is bounded and $k=|T|=O(\sqrt m)$. Then the following are equivalent.

* $\mu\to1$.
* A fraction tending to one of quotient labels $c$ admit **two distinct** labels $i,j$ with $i+j=c$ for which $T_i+T_j$ fills the entire fibre over $c$.
* The intersection of the ordinary sumsets over **all** shifts has density tending to one in $H$.

The same physical targets therefore survive every choice of shifts. The finite abelian groups $H$, their kernels and the quotient parities may vary. The original set can have holes. [Quotient-row equivalence](Green33MeanFullCells.lean) · [Common-target equivalence](Green33CommonShiftTargets.lean)

## The order-three endpoint

For cyclic groups of order $3m$, take the projection to $\mathbb Z/m$. The pinned Green 33 assertion is equivalent to existence of an unbounded sequence with $|T|/\sqrt{3m}\to\sqrt{8/3}$ and $\mu\to1$. It is also equivalent to existence at the same coefficient with **exact strict coverage after every shift**. Existence at the endpoint remains open. Any limiting ambient coefficient of a mean-full family is at least $\sqrt{8/3}$ for kernel order three and at least $\sqrt3$ for kernel order two. Attainability of the latter bound is open here. [Endpoint equivalences](Green33KernelThreeEndpoint.lean) · [Coefficient floors](Green33SmallKernelFloor.lean) · [Green, problem 33](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.33) · [Pinned statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean)

For the forward construction, lift a strict quotient basis using the two coordinates $\{0,1\}$ in the order-three kernel over every occupied label. Their sums fill the kernel, and two distinct quotient labels still give distinct physical summands after shifting. This doubles the size for every finite seed, including when $3\mid m$. For the reverse, take the labels $P$ whose layers have size at least two. At the order-three endpoint, $|P|/\sqrt m\to\sqrt2$ and the distinct-pair sums of $P$ miss $o(m)$ labels. The earlier strict approximate-cover theorem recovers the literal Green predicate. [Lift](Green33RobustDoubleLift.lean) · [Quotient extraction](Green33RobustQuotientExtraction.lean) · [Approximate covers](APPROXIMATE-COVERS.md)

The earlier three-layer theorem fixes the quotient order at three as the kernel grows. Here the kernel order is three and the number of independently shifted layers grows. The fixed-kernel binomial law describes mean coverage at the smaller physical coefficient $\sqrt2$. [Three quotient layers](Green33RobustThirdsLimit.lean) · [Fixed-kernel binomial law](FIXED-KERNEL-BINOMIAL.md)

## Finite estimates

Write $v$ for the number of quotient labels with a full mixed cell. For every integer $R\ge0$,
$$
1-v/m \le k/m+\frac{k^2}{2m(R+1)}+K^R(1-\mu).
$$
Diagonal pairs affect at most $k$ quotient labels. Away from these, a row with at most $R$ occupied mixed pairs and no full cell misses a given physical target with probability at least $K^{-R}$. The pairs use disjoint shift coordinates. Rows with more pairs cost at least $R+1$ apiece from a total of at most $\binom{k}{2}$. Taking $R$ large before passing to the limit proves the equivalence. [Finite bound](Green33ViableRowBudget.lean) · [Cell criterion](Green33ForcedKernelCells.lean) · [Row count](Green33ViableQuotientRows.lean)

Let $a,b,c$ count layers of sizes one, two and three. At kernel order two,
$$
6v+(a-b)^2+3b\le k^2.
$$
At kernel order three,
$$
8v+(a-c)^2+4c^2+4b(a+c)+4(b+c)\le k^2.
$$
A singleton needs a full opposite layer. All other viable rows lie in the distinct-pair sums of $P$. Writing $p=|P|$ and $w$ for the number of these sums, the order-three extraction gives $0\le k-2p$, $(k-2p)^2\le2(k^2-8v)$ and $4(v-w)\le(k-2p)^2$. [Finite stability and extraction](Green33RobustSlotBounds.lean)

## Checks and sources

Direct cyclic enumeration covered all 2,456 layer-size profiles for $K=2$, $1\le m\le6$ and $K=3$, $1\le m\le5$. For these kernel orders, every layer of a given size is a translate of one fixed subset. Enumerating all 42,908 distinct shifted subsets checked the common-target bounds, both small-kernel inequalities and the finite row estimate for $0\le R\le6$.

Replay `Green33KernelThreeEndpoint` and `Green33CommonShiftTargets` together. Both literal equivalences and all 38 public declarations in the ten new modules use only standard Lean axioms. The comparison uses the declaration at DeepMind revision `f606af160664c5a10952e9a957b100a1cd45bbeb`. Codex assisted with the proofs. The DeepMind issue records the statement formalization. Searches of DeepMind and Open Math Agents issues and PRs for Green 33 with kernel or layer-shift terms found no matching contribution. The Left to Solve solved index had no entry for the pinned declaration. [Replay instructions](../README.md#replay) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1589) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/3613) · [Left to Solve](https://lefttosolve.com/api/problems/Green33.green_33) · [Open Math Agents search](https://github.com/lefttosolve2/open-math-agents/issues?q=%22Green33%22+%22kernel%22)
