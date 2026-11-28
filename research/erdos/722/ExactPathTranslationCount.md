# Exact counts for a fixed path matching

Fix the path matching from the [unrestricted-filling construction](TypicalUnrestrictedFillings.md) on the affine Steiner quadruple system on $n=2^d$ points, $d\ge3$. Each base block takes any labelled Latin cube of order four, independently. Let $C_d$ be the number of resulting designs up to arbitrary permutations of their $4n$ points. Each counted class has a Steiner quadruple system representative of binary incidence rank $4n-d-1$. At $d=3$ the construction gives exactly
\[
C_3=38126953072314029194194246359699400579568896314556600658427904.
\]
This gives the same lower bound for the number of all rank-28 isomorphism classes on 32 points. [Exact count and representatives](Erdos722FixedPathSteinerCount.lean)

## A sum over affine dimensions

Put $B=\binom n3/4$. For a translation acting independently in the four-point fibres, write $Z$ for its zero set in the base. The number of fillings fixed by this translation factors over the $B$ base blocks. On a block with $s$ moving coordinates, the local factor has the following value. Lean obtains the table by reducing to 64 normalized cubes, counting incidences of cubes and translation directions, and evaluating all sixteen support patterns in the kernel. [Fixed-cube census](Erdos722LocalTranslationCensus.lean) · [product over blocks](Erdos722ExactFixedProduct.lean)

| Moving coordinates $s$ | 0 | 1 | 2 | 3 | 4 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Fixed labelled cubes | 55,296 | 0 | 5,760 | 768 | 1,536 |

A nonzero product requires that no affine quadruple has exactly three points in $Z$. Thus $Z$ is empty or it contains $x+y+z$ whenever it contains $x,y,z$. A nonempty such set is an affine flat. For $m=|Z|$, let $c_j$ count the blocks meeting $Z$ in exactly $j$ points. Counting triples, pairs and points in $Z$ gives
\[
c_4=\binom m3/4,\quad c_2=\binom m2(n-2)/2-6c_4,\quad
c_1=m\binom{n-1}2/3-2c_2-4c_4,\quad c_0=B-c_1-c_2-c_4 .
\]
There are $3^{n-m}$ translations with this individual zero set, each fixing $F(n,m)=55296^{c_4}5760^{c_2}768^{c_1}1536^{c_0}$ fillings. [Zero sets](Erdos722ZeroSetBurnside.lean) · [intersection numbers](Erdos722FlatBlockProfile.lean) · [fixed mass](Erdos722AffineFlatFixedMass.lean)

Define $P(n,0)=n$ and $P(n,r+1)=P(n,r)(n-2^r)$. Counting ordered affine frames gives $A(n,r)=P(n,r)/P(2^r,r)$ affine $r$-flats. The earlier point-map rigidity result identifies ordinary isomorphism classes with the translation orbits. Burnside's lemma therefore gives a formula with $d+2$ terms,
\[
4^n C_d=3^n F(n,0)+\sum_{r=0}^d A(n,r)\,3^{n-2^r}F(n,2^r).
\]
At $n=8$ the zero sets of sizes $0,1,2,4,8$ occur with multiplicities $1,8,28,14,1$. As an independent arithmetic check, enumerating the 65,536 translation functions and multiplying local factors on the fourteen XOR-zero blocks reproduces the stated $C_3$. [Frame count](Erdos722CountBinaryAffineFlats.lean) · [Burnside sum and kernel evaluation](Erdos722ExactPathClassCount.lean)

## First correction

Write $q=d-1$, $h=\binom{n/2}3/4$ and $H=(55296\cdot1536)^h5760^{B-2h}$. Each of the $2(n-1)$ affine hyperplanes contains $h$ whole blocks, misses $h$, and meets the rest in two points. Its translations contribute $3^{n/2}H$. If $E$ denotes the contribution from all smaller zero sets including the empty set, then
\[
4^n C_d=55296^B+2(n-1)3^{n/2}H+E,\qquad
0\le 2^{\lfloor B/32\rfloor} E\le 4^n H .
\]
For a flat of size at most $n/4$, at most $3B/8$ blocks meet it twice or four times. The resulting product bound separates all these translations from one hyperplane translation by the factor $2^{\lfloor B/32\rfloor}$. In particular,
\[
\lim_{d\to\infty}\frac{4^n C_d-55296^B}{2(n-1)3^{n/2}H}=1 .
\]
[Finite error bound](Erdos722HyperplaneCorrection.lean) · [limit](Erdos722FirstCorrectionLimit.lean)

## Scope and replay

Zinoviev and Zinoviev supplied Construction II. Counting labelled systems by binary rank and counting order-four quasigroups are established results. The preceding notebook result gave the unrestricted translation sum and its leading asymptotic. Here the local census evaluates that sum by dimension and determines its first correction for this particular matching. Historical priority for this evaluation is unestablished. [Construction II](https://www.moi.math.bas.bg/oc2013/a33.pdf) · [enumeration by rank](https://www.sciencedirect.com/science/article/pii/S0012365X20300352) · [Krotov and Potapov](https://arxiv.org/abs/0912.5453) · [earlier notebook calculation](https://github.com/vincentkoc/solved-conjectures/pull/472)

The pinned problem asks for existence for all $1\le r<k$ at every sufficiently large admissible order. The present count uses its exact predicate with $(r,k)=(3,4)$ at the stated powers of two. DeepMind, Left to Solve and Open Math Agents list work on the general existence problem. A search of those sources and the personal notebook found no matching evaluation of this fixed-path translation sum. [Canonical statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/722.lean) · [Left to Solve](https://www.lefttosolve.com/p/Erdos722.erdos_722) · [OMA assembly](https://github.com/lefttosolve2/open-math-agents/pull/35115)

From the pinned Formal Conjectures checkout run `lake env python3 "$NOTEBOOK/scripts/replay-research" Erdos722FixedPathSteinerCount`. The dependency closure includes the finite census, formula, limit and representative theorem.

A separate import of the pinned statement checked 20 comparisons, including the unrestricted equivalence relation and the order-32 rank. The axiom audit covered all 125 public declarations. Ten are axiom-free. The others use a subset of `propext`, `Classical.choice` and `Quot.sound`.
