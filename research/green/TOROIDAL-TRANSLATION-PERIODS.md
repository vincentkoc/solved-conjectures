# Translation periods of toroidal queen boards

Write $T(n)$ for the number of labelled toroidal queen placements in Green 97. A translation period is a pair $(a,b)$ satisfying $f(x+a)=f(x)+b$ for every row. Write $U(n)$ for the number of boards admitting a nonidentity translation. The following counts retain the labels of both axes. [Pinned predicate and counting problem](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/97.lean), [exact predicate comparison](Green97ToroidalBoardCount.lean)

For positive $d,m$ and a slope $k$ modulo $m$, precisely $m^d T(d)$ boards of size $dm$ admit translation by $(d,dk)$ if $k,k-1,k+1$ are all units modulo $m$. Every other slope fixes zero boards. Writing $L(m)$ for the number of such slopes, the number whose translation stabilizer has order divisible by $m$ is $L(m)m^dT(d)$. Both formulas include repeated prime factors of $dm$. [Fixed translation count](Green97TranslationFixedCount.lean), [divisor count](Green97DivisorPeriodCount.lean)

For $v\mid n$, put $W(n,v)=L(n/v)(n/v)^vT(v)$. A board of row-group index $j$ has a translation stabilizer of order $n/j$. For every $j\mid n$, exactly $\sum_{uv=j}\mu(u)W(n,v)$ boards have this index. The formula gives the count with trivial stabilizer at $j=n$. [Translation projection](Green97GraphTranslationStabilizer.lean), [Möbius inversion](Green97StabilizerInversion.lean)

## The exceptional contribution

For $n>1$ let $p$ be its smallest prime divisor. Then
\[
 W(n,n/p)\le U(n)\le W(n,n/p)+n^2n^{\lfloor n/(p+1)\rfloor},
 \qquad U(n)\le n^2n^{\lfloor n/p\rfloor}.
\]
Indeed, the horizontal projection identifies the translation stabilizer with a subgroup of the row group. Its proper indices divide $n$. Other than $n/p$, each is at most $n/(p+1)$. The boards of a prescribed index $v$ contribute at most $W(n,v)\le n\,n^v$. [Finite estimates](Green97DominantPeriod.lean), [all nontrivial stabilizers](Green97PeriodicQueensBound.lean)

Assume the positive root limit of Bowtell and Keevash with the exact pinned theorem type. Fix a prime $p\ge5$ and let $d$ tend to infinity through $d\equiv1,5\pmod 6$ for which $p$ is the smallest prime factor of $dp$. Then
\[
 U(dp)\sim (p-3)p^d T(d).
\]
Eventually the excess over this term is at most $2^{-d}$ times the term itself. For $p=5$ the formula $U(5d)\sim2\cdot 5^dT(d)$ holds on the full admissible filter of $d$. The same published input makes the number of boards with trivial translation stabilizer asymptotic to $T(n)$ on the full admissible filter of $n$. Thus an explicit relative asymptotic for those free boards would solve the pinned toroidal variant. The unrestricted explicit asymptotic remains open. [Fixed-prime asymptotic](Green97PeriodicMainTerm.lean), [the case of five](Green97FivePeriodAsymptotic.lean), [relative-asymptotic equivalence](Green97TranslationFreeReduction.lean), [Bowtell and Keevash, Theorem 1.2](https://arxiv.org/abs/2109.08083)

## Counting the lifts

On each residue class modulo $d$, the translation forces the map on the $m$ possible rows to have slope $k$. The two diagonal maps have slopes $k-1$ and $k+1$. Injectivity reduces to injectivity on the quotient and injectivity of the three fibre slopes. Each quotient board then lifts once for each of the $m^d$ choices of offsets. A section of the quotient suffices, so the argument also applies to the nonsplit extension at $25=5\cdot5$. [Fibre parametrization](Green97QueenFibreParameters.lean), [cyclic coordinates](Green97CyclicFibreChart.lean)

Weakley counts regular affine boards and their automorphism classes. His Proposition 14 gives $nL(n)$ regular boards, recovered here at $d=1$. Pólya’s product construction, as stated in Theorem 1.3 of Bača, López, Muntaner-Batle and Semaničová-Feňovčíková, and their modular product in Corollaries 3.1–3.2 give constructions of boards. Bell's Theorem 1 builds nonlinear modular solutions from multiplicative orbits. Here the fixed-translation count concerns every labelled toroidal board with the prescribed additive period, and Möbius inversion distinguishes its exact stabilizer. [Weakley, Proposition 14](https://ajc.maths.uq.edu.au/pdf/42/ajc_v42_p141.pdf), [Bača et al.](https://doi.org/10.1007/s00025-020-1166-9), [Bell](https://combinatorialpress.com/article/ars/Volume%20078/volume-78-paper-14.pdf), [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1753)

## Verification

Lean 4.33.1 independently rebuilt and kernel-replayed all 19 proof modules. The 101 named axiom reports matched on the development objects, rebuilt objects and pinned host comparison. Every report used only axioms among `propext`, `Classical.choice` and `Quot.sound`. The comparison recovers the precise toroidal diagonal predicates, the labelled count and the type of the asymptotic question. It also computes 31,250 fixed boards in modulus 25 at slope two. The asymptotic declarations take the Bowtell–Keevash input as an explicit hypothesis.

Exhaustive enumeration for all degrees from 1 through 11 and for 13 checked 113 divisor/slope cells. Of the 4,524 boards at 13, 130 have stabilizer order 13 and 4,394 have trivial stabilizer. At 25, reconstruction at slopes two and three checked all 62,500 periodic boards. Exactly 62,250 have stabilizer order five, and 250 have stabilizer order 25.
