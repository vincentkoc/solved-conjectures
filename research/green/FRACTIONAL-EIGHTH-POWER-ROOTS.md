# Fractional covers and eighth-power roots

At each fixed exponent $c>0$, the unrestricted root estimate in Green 29 with some constant $C>0$ is equivalent to the estimate with $C=1$ for every fractional cover of the square by left translates. The equivalence holds in arbitrary groups. Every admissible exponent satisfies $c\ge\log 3/\log 2$, with equality sufficient on all centered integer cubes $[-m,m]^d$. Existence of a uniform exponent for general approximate groups remains open. [Pinned Green 29](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/29.lean), [Breuillard–Green–Tao, Problem 6.6](https://arxiv.org/abs/1301.7718).

## The fixed-exponent equivalence

Let $A$ be a finite symmetric subset of a group containing the identity. An ordinary parameter $K\ge1$ allows at most $K$ left translates of $A$ to cover $A^2$. A fractional parameter $K$ allows a finitely supported probability distribution on centers such that $\Pr(x\in gA)\ge1/K$ for each $x\in A^2$. Define $R(A)$ as the largest cardinality of a finite set $S$ with $S^8\subseteq A^4$. The root $S$ can lie anywhere in the ambient group.

**Green29FractionalRootCriterion.fixed_exponent** proves that the following two statements are equivalent for the same $c>0$.

- Some $C>0$ satisfies $C|A|\le K^c R(A)$ for all ordinary covers in all groups.
- Every fractional cover in every group satisfies $|A|\le K^c R(A)$.

Write $A^{\times d}$ for the Cartesian power. The projections of any admissible root of this power are admissible roots in each coordinate. Conversely the product of optimal roots is admissible. Hence $R(A^{\times d})=R(A)^d$. [Capacity and product law](Green29CartesianRootCapacity.lean).

Under independent sampling of $d$ centers, each point in $(A^2)^{\times d}$ is covered with probability at least $K^{-d}$. Greedily choosing a translate covering at least the mean number of remaining points gives an ordinary cover with at most $P_d=\lceil K^d\rceil(d|A^2|+1)$ translates. For $d\ge1$, $P_d\le2(|A^2|+1)dK^d$. The ordinary estimate on each power gives $C|A|^d\le P_d^cR(A)^d$. Taking exponential growth rates proves the fractional estimate. Conversely the uniform measure on the centers of an ordinary cover suffices. This uses the Cartesian-product covering principle of Ahlswede, whose Theorem 1 gives a sharper dependence on the underlying set size. [Ahlswede, *On Set Coverings in Cartesian Product Spaces*](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/74.pdf), [rounding](Green29ProductCoverRounding.lean), [approximate-group parameter](Green29ApproximateCartesianPowers.lean), [fixed-exponent equivalence](Green29FractionalRootCriterion.lean).

## Exact integer boxes

For $A=[-m,m]^d\subseteq\mathbb Z^d$ with $m\ge1$, the least ordinary and fractional parameters each equal $2^d$. In every coordinate the centers $-m$ and $m$ cover the doubled interval. One translate can hit at most one of the $2^d$ corners of $[-2m,2m]^d$. Summing the fractional constraints at these corners gives $K\ge2^d$. The packing certificate applies to any set of target points meeting each translate in at most one point. [Ordinary cover](Green29ExactBoxCover.lean), [fractional packing certificate](Green29FractionalBoxPacking.lean).

In one dimension, $8S\subseteq[-4m,4m]$ if and only if $S\subseteq[-\lfloor m/2\rfloor,\lfloor m/2\rfloor]$. Hence $R(A)=(2\lfloor m/2\rfloor+1)^d$. At $m=1$, the input has size $3^d$ and the largest root has size one. Since $2m+1\le3(2\lfloor m/2\rfloor+1)$ for every $m$, the exponent $\log 3/\log 2$ works for this entire family. [Interval roots](Green29IntegerIntervalRoots.lean), [sharp exponent on boxes](Green29TernaryRootObstruction.lean).

Green's printed Problem 29 imposes $S\subseteq A$. The pinned main declaration has unrestricted roots and separately records the subset counterexample. OMA's known variant allows arbitrary dependence on $K$. Its dyadic reduction splits the abelian and nonabelian cases at a smaller universe. The fractional equivalence preserves the same exponent across all ordinary and fractional covers. [Green's problem list](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf), [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1564), [subset counterexample](https://github.com/KitaKen1/green-29-counterexample/blob/1cbf80c3d5a333b2b79c203c0d60129924c8c712/lean/Green29FC.lean), [known variant](https://github.com/lefttosolve2/open-math-agents/pull/1802), [dyadic reduction](https://github.com/lefttosolve2/open-math-agents/pull/127622).

## Verification

All 13 modules were independently compiled and replayed in Lean 4.33.1. The 49 named axiom reports agreed with the pinned-host comparison and used only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. The host inventory checked 282 source files and 1,410 object components. Replay log SHA-256: `48aa68dd06ba15d39fd24ca8dc47a7d1ec42428ee51338e3a290cec46514acb9`. Finite checks independently tested all 2,720 subsets in the four one-dimensional windows $[-m-1,m+1]$ for $1\le m\le4$, plus the covers and corner certificates on 12 boxes with $1\le m\le3$ and $0\le d\le3$.

From the pinned Formal Conjectures Lake environment, run the notebook's `scripts/replay-research` with the module name `Green29TernaryRootObstruction`. Its imports include the general equivalence and all box proofs.
