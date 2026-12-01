# A height obstruction for Euler hyperbricks

If $c<\pi^2/36$, then for all sufficiently large $n$, every $n$-dimensional Euler hyperbrick with positive integral sides $a_1,\ldots,a_n$ satisfies
$$
 \sum_{i=1}^n\log a_i>c n^3,\qquad \max_i a_i>\exp(cn^2).
$$
The onset depends only on $c$. The dimension and side predicates are those of the pinned DeepMind problem: $a_i^2+a_j^2$ is a square for each distinct pair of indices. Equivalently, at every sufficiently large dimension the catalog existence question can restrict its witnesses to the displayed height range. Existence in each dimension greater than three, including dimension four, remains open. [Ordinary height and the original declaration](EulerBrickOrdinaryHeight.lean.in) · [Pinned Euler brick source](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/EulerBrick.lean)

## Why entire valuation levels are constrained

Fix a prime $p\equiv3,5\pmod 8$ and an exponent $t\ge0$. Divide the sides with $v_p(a_i)=t$ by $p^t$. Their pairwise sums of squares are still integral squares, since $p^{2t}\mid z^2$ implies $p^t\mid z$. The squares of their residues are distinct: a repetition would make twice a nonzero square a square modulo $p$, contrary to the quadratic character of two. The resulting $m$ residues form a clique in the Paley sum graph (zero is allowed in a sum). [Normalized square roots and the injective map](EulerBrickPrimeOccupancy.lean)

For a set $A$ of $m$ such squared residues put $R(x)=\sum_{a\in A}\chi(x+a)$. Orthogonality gives $\sum_x R(x)^2=m(p-m)$. For $x\in A$, off-diagonal summands are $1$ apart from at most one zero; the diagonal can cost two. Thus $R(x)\ge m-3$. When $m\ge3$ this gives $(m-3)^2+m\le p$. In particular each valuation occurs at most $h_p=\lfloor\sqrt p\rfloor+3$ times. The square-root clique bound has precedent in Chi Hoi Yip’s Corollary 3.4. The argument here derives the bound by a quadratic-character second moment. [Character identity](EulerBrickCharacterCorrelation.lean) · [Second moment](EulerBrickSquareSumCliques.lean) · [Yip, *Restricted sumsets in multiplicative subgroups*](https://arxiv.org/abs/2309.10950)

## Counting the forced prime powers

For any finite collection $P$ of these primes and any $J\ge1$, at least $(n-jh_p)_+$ sides are divisible by $p^j$. Consequently
$$
 \sum_{p\in P}\log p\sum_{j=1}^J(n-jh_p)_+ \ \le\ \sum_i\log a_i.
$$
This finite certificate uses no distributional hypothesis. With $T(X)=\sum_{p\le X,\ p\equiv3,5\ (8)}\log p$ it also bounds
$$
 \sum_{k=0}^{n-1}\sum_{j=1}^J T\!\left((\lfloor k/j\rfloor-3)_+^2\right)
 \ \le\ \sum_i\log a_i.
$$
[Valuation multiplicities](EulerBrickValuationLayers.lean) · [Finite product bound](EulerBrickPrimePowerBudget.lean)

The ordinary prime number theorem in the two reduced classes modulo eight gives $T(X)/X\to1/2$. For each fixed $j$, the prime weight in the last sum divided by $k^2$ tends to $1/(2j^2)$. Summation over $k<n$ gives an asymptotic lower coefficient $\tfrac16\sum_{j=1}^J j^{-2}$ at scale $n^3$. Sending $J$ to infinity yields every strict coefficient below $\pi^2/36$. [Cubic summation](EulerBrickCubicSummation.lean) · [Height transfer](EulerBrickDimensionHeight.lean) · [Ordinary progression input](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/PrimeNumberTheoremAnd/Wiener.lean)

From the pinned Formal Conjectures Lake environment run `lake env python3 "$runner" EulerBrickDimensionHeight`, with `runner` set to the notebook replay script. For the unconditional theorem, include the pinned Wiener objects and the notebook objects in `LEAN_PATH` and elaborate the supplemental source as `EulerBrickOrdinaryHeight.lean`. It uses the independently checked `WeakPNT_AP` and bounds the higher-prime-power weight by mathlib’s Chebyshev estimate. [External Wiener source](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/PrimeNumberTheoremAnd/Wiener.lean) · [LeanArchitect dependency](https://github.com/hanwenzhu/LeanArchitect/tree/0f5bc0209ae02a7fb0cfe7d113d4094542cee221)
