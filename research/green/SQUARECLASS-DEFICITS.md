# Bounded deficits inside each squareclass

Fix a positive integer \(a\) and a nonnegative integer \(H\). Write \(k=av^2\). Call \(v\) eligible if there is a finite abelian group \(G\) and a set \(A\subseteq G\) with
\[
 A+A=G,\qquad |A|\le k,\qquad k^2\le 2|G|+H.
\]
The eligible \(v\) have **upper Banach density zero**. For every choice of starting points \(b(V)\), the fraction of eligible integers in \([b(V),b(V)+V)\) tends to zero as \(V\to\infty\). The group and its order may vary at each index. The same theorem holds for exact sizes \(|A|=av^2\). The earlier density theorem over all sizes allowed an entire sparse sequence \(av^2\) to be exceptional. [Exact sizes](Green33SquareRootDeficitDensity.lean) · [Size budgets](Green33SquareBudgetLattice.lean) · [Earlier all-size theorem](BOUNDED-ABELIAN-DEFICITS.md)

## The half-integer in a nonzero fiber

Fix an odd prime factor \(p\) of the group order. Sufficiently large bounded-deficit bases are symmetric under some reflection. Project onto a cyclic group of order \(p\), center the reflection, and evaluate Fourier inversion at a nonzero element. The sign expansion of the real character coefficients gives a finite set of pairs \((T,U)\) and a constant \(W\) such that each eligible large \(v\) satisfies
\[
 \lvert z-vT-U\rvert\le W/v
\]
for some pair and some integer \(z\). Here \(T\) includes a factor \(\sqrt a\). Both \(T\) and \(U-1/2\) are algebraic integers. Indeed, the nontrivial characters sum to \(-1\) at a nonzero element. After extracting half of that sum with the sign from the constant correction, the remaining terms are signed sums of roots of unity. [Fiber readout](Green33SquareFiberReadout.lean) · [Integral character sums](Green33IntegralFourierOffsets.lean)

If \(T\) is rational, it is an integer, whereas \(U\) cannot be an integer. Thus the error stays bounded away from zero. For irrational \(T\), at each fixed positive integer separation \(h\), the complex number \(hT\) has positive distance from the closed integer lattice. Two sufficiently late witnesses of the same pattern cannot be \(h\) places apart. For any block length \(D\), each pattern contributes at most one late index per block, uniformly in the starting point. There are finitely many patterns at this prime. [Arithmetic separation](Green33AlgebraicSquareSeparation.lean) · [Block count](Green33SparseSquareBlocks.lean) · [Prime-divisor bound](Green33PrimeRootDensity.lean)

## Sieving the root indices

Write \(a^2v^4+2=2|G|+j\). The order and deficit bounds give \(0\le j\le H+2\). At a prime \(p>a\) for which \(a^2x^4=j-2\bmod p\) is soluble, orders coprime to \(p\) exclude at least one residue class of \(v\). The prime supply depends on the signed gap.

| Signed gap | Progression for \(p\) | Fourth-power calculation |
| --- | --- | --- |
| \(-2\) | \(3\bmod 8\) | \(-2\) is a square. Every square is a fourth power at these primes, including \(a^2\). |
| \(-1\) | \(1\bmod 8(a+2)!\) | \(-1\) is a fourth power and \(a\) is a square. |
| \(0,\ldots,H\) | \(-1\bmod 8(H+2)!\) | Quadratic reciprocity makes every integer from zero through \(H+2\) a square. These primes are three modulo four. |

In each row the sum of the reciprocal primes diverges after discarding primes at most \(a\). For any prescribed \(\delta>0\), choose finitely many with product \(P\) such that \(\varphi(P)/P\le\delta\). CRT bounds the indices avoiding all their excluded classes in any length-\(V\) interval by \((\lfloor V/P\rfloor+1)\varphi(P)\). The fixed-prime contribution from orders divisible by a selected prime has vanishing proportion by the block estimate. Summing over the fixed list of signed gaps proves the claim. [Fourth-power progressions](Green33QuarticGapProgressions.lean) · [Thin finite periods](Green33QuarticSievePeriods.lean) · [Reciprocal-prime supply](../arxiv/1104.1579/CunninghamPrimePeriodSupply.lean) · [Translated finite partition](Green33SquareRootPartition.lean)

## Radius-two lattice coverings

Fix \(e,t\ge0\) and let \(n=e+2(2e+1)v(v+1)\), so \(2n+1=(2e+1)(2v+1)^2\). The indices \(v\) admitting a finite-index lattice \(L\subseteq\mathbb Z^n\) of Lee covering radius at most two and
\[
 2n^2+2n+1-[\mathbb Z^n:L]\le t
\]
also have upper Banach density zero. Indeed the coordinate images and zero in \(\mathbb Z^n/L\) give the required size budget \(2n+1\) with \(H=2t\). The interval of root indices doubles in length under \(v\mapsto 2v+1\). [Covering transfer](Green33SquareBudgetLattice.lean) · [Index and Lee metric](Green33LeeLatticeCover.lean)

Leung and Zhou exclude perfect radius-two lattice tilings in every dimension at least three. He and Zhou study defect-one diameter-two abelian Cayley graphs, and Xu and Zhou study almost-perfect linear packings. Chen, Huang and Luo's preprint gives a strict covering density gap at fixed dimension and radius. Here the radius and additive surplus are fixed while the dimension ranges through the displayed quadratic sequence. For Graham and Sloane's cyclic ordinary bases, a bounded squared-size deficit is stronger than the relative error in Green 33. The latter remains open. [Leung and Zhou](https://arxiv.org/abs/1808.08520) · [He and Zhou](https://doi.org/10.1007/s10801-023-01241-7) · [Xu and Zhou](https://arxiv.org/abs/2210.03361) · [Chen, Huang and Luo](https://arxiv.org/abs/2610.34291) · [Graham and Sloane](https://doi.org/10.1137/0601045) · [Pinned Green 33](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean#L43-L49) · [Statement issue](https://github.com/google-deepmind/formal-conjectures/issues/1589) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/3613)

Finite tests checked 2,016 prime and gap choices, including both negative gaps and all multipliers from one to eight. The focused Lean 4.33.1 replay rooted at **Green33SquareBudgetLattice** checks 82 notebook modules. The eleven touched Lean files include 20 axiom reports. Codex assisted with the formalization. [Replay instructions](../README.md#replay)
