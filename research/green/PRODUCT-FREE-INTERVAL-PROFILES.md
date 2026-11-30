# Green 3. Product-free unions of a fixed number of intervals

For an integer $k\ge 1$ and $0<d<1$, the greatest Lebesgue measure of a product-free union of at most $k$ open intervals in $[0,1]$ with supremum $d$ is
\[
F_k(d)=\frac{d(1-d^{3k})}{1+d+d^2}.
\]
Equality is attained by the intervals $(d^{3j+2},d^{3j+1})$ for $0\le j<k$. Empty intervals allow padding, and the upper bound permits overlaps. The upper bound also holds at a prescribed supremum without the interior restriction. [Upper bound and attainment](Green3FiniteComponents.lean)

Let $M_k=\max_{0\le d\le1}F_k(d)$. An admissible union attains $M_k$, and its deficit satisfies
\[
\lim_{k\to\infty}\frac{1/3-M_k}{(\log k/k)^2}=\frac4{81}.
\]
The maximum is over all finite families with that budget, including families whose upper endpoint varies with $k$. Franchi, Gowers and Yip proved the unrestricted bound for open product-free sets. Their theorem solves Green's original question. [Attained maximum](Green3OptimalComponentMeasure.lean), [sharp asymptotic](Green3SharpComponentDeficit.lean), [Franchi–Gowers–Yip, Theorem 1.1](https://arxiv.org/abs/2607.06073), [pinned declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/3.lean)

## Finite counting argument

Approximate a compact subset using a geometric mesh with ratio $q<1$. Write $T$ for the occupied exponents and $a=\min T$. The discrete three-prefix matching attributed below gives $3|T|$ distinct nonnegative exponents. Its bounds on their sizes give a geometric-weight comparison with the first $3|T|$ exponents. Inside any one interval the occupied exponents have span strictly less than $a$. Otherwise the interval would contain both $q^j$ and its product with the occupied point $q^a$. Thus $|T|\le ka$. Keeping the finite geometric tail gives the upper bound at $q^a$. Include a point arbitrarily close to $d$ in the compact set to pass to the prescribed endpoint. The lower construction truncates Green's period-three example. [Finite weight comparison](Green3FiniteMeshBounds.lean), [component count](Green3ComponentMeshCounts.lean), [Green's Problem 3](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf)

The loss splits into $(1-d)^2/[3(1+d+d^2)]$ and $d^{3k+1}/(1+d+d^2)$. Testing $d=\exp[-2\log k/(3k)]$ gives the asymptotic upper bound on the deficit. Splitting all endpoints at $\exp[-2(\log k-\log\log k)/(3k)]$ bounds the deficit from below with the same coefficient. [Endpoint estimates](Green3ComponentTailLimits.lean)

## Two intervals

Suppose the two nonempty intervals are $(a,b),(c,d)$ with $0\le a<b\le c<d<1$. Write $D=F_2(d)-(b-a)-(d-c)$. Either $D\ge d^4(1-d)$ or
\[
D\ge(a-bd)+(1-d)(c^2-b)+(c-d^2)/2,
\]
with each summand nonnegative. Hence equality forces $(a,b,c)=(d^5,d^4,d^2)$. [Stability and uniqueness](Green3TwoIntervalRigidity.lean)

## Sources and attribution

The three-shift estimate is Lemma 2.1 of Franchi, Gowers and Yip. The authors' Lean project formalized their proof with Aristotle, and LDJAI supplied its catalogue wrapper. The discrete implementation used here was written by Deldor14. The notebook extracts the critical discrepancy cases, prefix bounds and matching into a namespaced module and adapts the compact mesh step. The finite truncation, interval count, attainment, deficit and two-interval stability are the scope of this entry. [Paper](https://arxiv.org/html/2607.06073v1), [authors' Lean project](https://github.com/leo-franchi/Product-free-subsets-lean/blob/85e0c5b25c3eddb39bf08b4d136a3362890ee1c4/RequestProject/Main1.lean), [catalogue wrapper](https://github.com/LDJAI/Product-free-subsets-lean/blob/a3b73d37613bb97ca3e2379f6dfaf28f94b91b02/RequestProject/Green3LeftToSolve.lean), [Deldor14's merged proof](https://github.com/lefttosolve2/open-math-agents/pull/5869), [catalogue discussion](https://github.com/lefttosolve2/open-math-agents/issues/4848)

Left to Solve. Copyright 2026 Guillaume Baud and the Left to Solve contributors. The extracted and adapted proof portions are distributed under the Apache License, Version 2.0. The source revision below publishes the same proof blob as the merged contribution and supplies its licence and notice. [Licensed source](https://github.com/lefttosolve2/open-math-agents/blob/97b513733dd705c01e0cbbf017abdbd0f98f98b5/proofs/Green3.green_3.lean), [upstream notice](https://github.com/lefttosolve2/open-math-agents/blob/97b513733dd705c01e0cbbf017abdbd0f98f98b5/NOTICE), [distributed licence](separators/LICENSE-OMA.txt)

## Verification

Lean 4.33.1 independently rebuilt and kernel-replayed all 14 modules. The 373 named axiom reports matched on development objects, independent objects and the host comparison. This includes 314 declarations in the extracted prefix input. All reports used only axioms among `propext`, `Classical.choice` and `Quot.sound`. The host comparison checked the pinned quantifiers and hypotheses, the product-free predicate, the fixed-endpoint estimate, the attained maximum and the asymptotic coefficient. The pin inventory covered 282 upstream sources and 1,410 object components.
