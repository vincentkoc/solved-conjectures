# A sieve for rounded asymmetric cyclic bases

Let \(E(N)\) count the orders \(1\le q\le N\) admitting a set \(A\subseteq\mathbb Z/q\mathbb Z\) with \(A+A=\mathbb Z/q\mathbb Z\), \(|A|\le\lceil\sqrt{2q}\rceil\), and no \(c\) with \(c-A=A\). Then
\[
  \lim_{N\to\infty}\frac{E(N)}{\sqrt N}=0.
\]
There is no condition on the factors of \(q\). The exact cardinalities of all such bases have natural density zero as well. The first limit improves the preceding \(O(\sqrt N)\) bound even on the scale of the candidate orders. [Order limit](Green33ExceptionalOrderSieve.lean) · [Size limit](Green33ExceptionalBasisSizes.lean) · [Rounded predicate](Green33OneLabelExceptionalOrders.lean)

## Counting orders by the preceding square

For a sufficiently large witness put \(m=|A|-1\). The constant-ten theorem places \(2q=m^2+j\) with \(1\le j\le10\). The fixed-quotient theorem bounds the contribution of orders divisible by any member of a fixed finite set \(S\) of odd primes by \(O_S(N^{1/4})\). The remaining orders can be counted by sieving \(m\) for each of the ten gaps. [Constant-ten bound](SQUARE-GAP.md) · [Fixed-quotient estimate](ODD-QUOTIENT-EXCEPTIONS.md)

Take primes \(p\equiv1\pmod{840}\). Since \(840=8\cdot3\cdot5\cdot7\), quadratic reciprocity and its supplements make each of \(-1,2,3,5,7\) a square modulo \(p\). Thus \(-j\) has a square root for every possible gap. Let \(P=\prod_{p\in S}p\); for each \(j\) choose a simultaneous root \(b_j\) by CRT. If no \(p\in S\) divides \(q\), then \(\gcd(m+b_j,P)=1\): otherwise \(p\mid m^2+j=2q\), and \(p\) is odd. Each block of \(P\) consecutive values of \(m\) therefore contributes at most \(\varphi(P)\) candidates per gap. [Splitting progression](Green33SieveSquareRoots.lean) · [Periodic count](Green33SievePeriodic.lean)

More precisely, if \(K=\lceil\sqrt{2N}\rceil\) and \(E_S(N)\) counts exceptional orders divisible by some \(p\in S\), then
\[
 E(N)\le E_S(N)+(10^{216})^2+2+
       10\bigl(\lfloor K/P\rfloor+1\bigr)\varphi(P).
\]
The additive constant covers the finite range below the square-gap theorem. The inequality permits the empty sieve and retains the last incomplete block. [Finite partition](Green33SieveExceptionCover.lean)

The reciprocal sum over primes in the reduced progression \(1\bmod840\) diverges. We reuse the notebook's proof of that general theorem, which uses Dirichlet's theorem in Mathlib. The elementary product inequality
\[
  \frac{\varphi(P)}{P}\left(1+\sum_{p\in S}\frac1p\right)\le1
\]
now gives a finite \(S\) with \(\varphi(P)/P\) as small as desired. Fix this \(S\) first, divide the finite partition by \(\sqrt N\), and let \(N\) tend to infinity. The factor-dependent fourth-root constant disappears in this order of limits. [Prime supply](../arxiv/1104.1579/CunninghamPrimePeriodSupply.lean) · [Totient argument](Green33SievePrimeSupply.lean)

If \(k<K\) occurs, the elementary order bound \(2q\le k^2+2\) gives \(q\le K^2+2\). For any such \(q\), the ceiling condition and \(k\ge1\) allow only \(k=\lceil\sqrt{2q}\rceil\) or \(k=\lceil\sqrt{2q}\rceil-1\). Hence the number of eligible sizes below \(K\) is at most \(2E(K^2+2)=o(K)\). [Size comparison](Green33ExceptionalBasisSizes.lean)

## Scope and verification

The canonical Green 33 declaration allows relative error tending to zero and permits symmetric bases. Here the ceiling and the absence of a reflection are both hypotheses. The estimates allow infinitely many exceptional orders. Haanpää treats ordinary finite abelian sum covers. Xu and Zhou study a related near-perfect Lee packing condition. [Pinned Green 33](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean#L43-L49) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1589) · [Haanpää](https://cs.uwaterloo.ca/journals/JIS/VOL7/Haanpaa/haanpaa.html) · [Xu and Zhou](https://www.wcc2022.uni-rostock.de/storages/uni-rostock/Tagungen/WCC_2022_paper_29.pdf)

A finite arithmetic cross-check found roots for all 140 prime-gap pairs through 25,200 and tested the periodic injection at 205,770 input positions, including incomplete blocks. The first CRT test combined the primes 2,521 and 3,361. The focused Lean 4.33.1 replay of **Green33ExceptionalBasisSizes** checks 64 notebook modules. All 11 new public theorem reports use at most **propext**, **Classical.choice** and **Quot.sound**. Codex assisted with the formalization. [Replay instructions](../README.md#replay)
