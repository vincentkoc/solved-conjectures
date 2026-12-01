# Prescribed omissions and minimum binary sumset roots

Let $N=2^n$. For a set $D$ of nonzero elements of $\mathbb F_2^n$, let $b_n(D)$ denote the minimum size of a set $W$ satisfying $W+W=\mathbb F_2^n\setminus D$, whenever a root exists. If $|D|=o(\sqrt N/(\log N)^4)$, every prescribed $D$ has a root in all sufficiently large dimensions. The minimum has the same asymptotic coefficient as a basis for the entire cube. In odd dimensions $b_{2m+1}(D)/2^{m+1}\to1$. In even dimensions $b_{2m}(D)/2^m$ tends to the ordinary even basis coefficient $c$, with $\sqrt2\le c\le51/32$. [Even and odd limits](half-power-mask-roots/Green51HalfPowerParityLimits.lean)

The formal bounds are uniform. For each error tolerance there is a constant $K$ such that, for both parities separately, every sufficiently large $m$ and every $D$ with $K(m+1)^4|D|\le2^m$ meet that tolerance. In particular, any fixed $\varepsilon>0$ permits all $|D|\le N^{1/2-\varepsilon}$. The earlier shared-line construction reached the ordinary coefficient below exponent $3/8$. [Uniform estimate](half-power-mask-roots/Green51ThinRootUniformLimits.lean) · [Earlier construction](SHARED-LINE-MASK-COEFFICIENTS.md)

## Short roots for a uniform omission set

In any finite abelian group of exponent two and order $N$, choose a uniform $d$-element subset of the nonzero elements. For $1\le d$ with $3d<N$, the probability that its complement is $W+W$ for some $|W|\le d$ is at most $2d/(N-d)$. For every $d$ with $3d<N$ at least one omission set requires every root to have more than $d$ elements. Thus, for $d$ a sufficiently large constant multiple of $\sqrt N$, almost every such mask rules out a root of any specified smaller multiple of $\sqrt N$. The denominator counts every $d$-element omission set. [Counting theorem](half-power-mask-roots/Green51BinaryRootCountingBarrier.lean)

Translate a nonempty root to contain zero. Removing zero then encodes the mask using fewer than $d$ of the other $N-1$ labels. The binomial recurrence bounds the number of these encodings compared with $\binom{N-1}d$. Alon’s Theorem 4.1 already gives unrestricted root existence for dense complements in a larger omission range, and Proposition 4.2 constructs complements of order-$\sqrt N$ masks that admit no root. Alon and Zamir count binary sumsets without fixing their omission size. [Alon, §4](https://web.math.princeton.edu/~nalon/PDFS/sumset.pdf) · [Alon and Zamir](https://arxiv.org/abs/2403.16589)

## Construction

Lift a fixed binary basis along lines in a plane over $\mathbb F_q$. For a chosen slope, divide its affected lines into classes according to their omission multiplicities. If the fibre at a label $i$ contains $n_i$ omissions, a line $j$ can encounter a forbidden sum only through labels in its class or in the translate of that class by $j$. For a bin with $n_i\le h$, give two different labels $i,j$ the edge weight $h+n_{i+j}$. Minimizing the total monochromatic edge weight over $g$ colors bounds each vertex's same-color weight by its total weight divided by $g$. This is the local recoloring argument from Lovász’s graph decomposition theorem. [Local recoloring](half-power-mask-roots/Green51LocalColorLoad.lean) · [Visible omissions](half-power-mask-roots/Green51DyadicFibreBank.lean) · [Lovász’s bibliography, *On decomposition of graphs*](https://lovasz.web.elte.hu/public23.pdf)

For $y$ labels and $d$ omissions the visible count in a color class is at most $h+(yh+d)/g$. Choose complementary summand widths $q/w$ and $w=64h$. A heavy bin has $yh\le2d$. Taking $g=1+\lfloor128dw/q\rfloor$ controls collisions and costs at most $q/w+256d$ per round over all its colors. A single color suffices for the light bin. Summing over the bins and the repair rounds gives a finite overhead quadratic in the dimension. Choosing the smallest sufficient binary width squares this overhead in the condition on $d$. [Color-class repair](half-power-mask-roots/Green51PartitionedRepairRows.lean) · [Finite budget](half-power-mask-roots/Green51BinaryHalfScaleBudgets.lean) · [Seed lift](half-power-mask-roots/Green51ThinMaskSeedBounds.lean)

The seed coefficients use the earlier power-group limit, Wu’s even-dimensional construction, and the odd-dimensional Kohlmeyer–Kruer seeds formalized by Faldor. Green 51’s canonical worst-case affine-subspace question remains open. [Ordinary parity limits](MULTIPLE-BASES-IN-ABELIAN-POWERS.md) · [Odd basis limit](ODD-BINARY-BASIS-OPTIMUM.md) · [Pinned Green 51](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/51.lean)

Finite checks enumerated 65,812 roots in binary groups of orders two through 16 and 4,978 omission masks in the counting range. For $N=16$ and $d=5$, exactly 168 of 3,003 masks admitted a root of size at most five. Separate tests checked 9,375 parameter choices and 420 weighted graphs with 70,800 colorings in total.

Independent qualification checked 101 notebook source hashes and 105 kernel objects. There were 82 prior dependency-closed receipts and 23 fresh checks, including the pinned Green 40, 51 and 53 modules and the literal comparison. The 19 new modules matched independently compiled objects byte for byte. All 38 new declarations and 296 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51HalfPowerParityLimits
~~~
