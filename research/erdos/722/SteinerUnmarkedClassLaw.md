# A joint local limit for unmarked Steiner point groups

Fix a maximal filling of the four-fibre Steiner quadruple construction on \(4\cdot2^d\) points, \(d\ge3\). Among the full automorphism groups realized by the fillings, take those contained in the fixed maximal group and containing its uniform fibre translations. Identify groups conjugate by any permutation of the points. Give each resulting class equal probability. Write \(K\) for the dimension of the common intersection of its three binary subspaces \(U_1,U_2,U_3\), and \(S=\sum_i(\dim U_i-K)\) for the sum of their residual dimensions. The ordered pair also determines the group index in the maximal group, \(2^{2K+S}\). [Attainable groups](Erdos722LabelledGroupCoordinates.lean) · [Complete class invariant](SteinerUnmarkedPointGroups.md) · [Literal group index](Erdos722IntrinsicStatisticsFibres.lean)

Let \(P_d(k,s)=\Pr(K=k,S=s)\). Uniformly over all integer cells \(k,s\ge0\), all maximal gauges and all block offsets,
\[
 d^2 P_d(k,s)=\frac{40}{3}h(k/d,s/d)^3+o(1),
 \qquad h(x,y)=\max\{0,\min(y,\,3(1-x)-2y)\}.
\]
The positive limiting values occur at \(0\le x<1\) and \(0<y<3(1-x)/2\). At fixed \(x\), the two linear pieces meet at \(y=1-x\). The theorem includes the boundary and cells outside the attainable region. [Uniform error and limit](Erdos722UniformUnmarkedClassLaw.lean) · [Limit along every convergent sequence of ranks](Erdos722JointClassLocalLimit.lean)

The core alone has a simple exact tail. If \(C_d\) is the full class count, there are \(C_{d-k}\) classes with \(K\ge k\) for \(0\le k\le d\), and zero beyond \(d\). Subtracting \(k\) from the core is a bijection. Hence for every sequence \(k_d/d\to x\ge0\),
\[
 \Pr(K\ge k_d)\ \longrightarrow\ \max(0,1-x)^5.
\]
In particular, the fraction with core at least half the ambient dimension tends to \(1/32\). At \(d=8\) the exact fraction is \(33/233\). The two formulas agree under integration. Writing \(a=1-x\), the integrals of \(h(x,y)^3\) over \([0,a]\) and \([a,3a/2]\) are \(a^4/4\) and \(a^4/8\). Multiplication by \(40/3\) gives the marginal density \(5(1-x)^4\). [Tail bijection](Erdos722UnmarkedCoreTails.lean) · [Survival function on the actual quotient](Erdos722UnmarkedCoreSurvival.lean)

## From counts to probabilities

The earlier classification identifies classes with the nonnegative solutions of \(k+t+3u+2v+w+2z=d\). The second statistic is \(s=3u+2v+w+3z\). If \(k\le d\) and \(2s\le3(d-k)\), the cell count is \(Q(r)\), where \(Q(n)\) counts solutions of \(3u+2v+w+3z=n\) and \(r=s-3\max(0,s-(d-k))\). Otherwise the cell is empty. The preceding work gave \(C_d\sim d^5/1440\), shifted cubic bounds for \(Q\), and the largest multiplicity for a triple of group statistics. [Class growth](Erdos722ConjugacyClassGrowth.lean) · [Exact levels](Erdos722FixedConjugacyLevels.lean) · [Previous multiplicity result](https://github.com/vincentkoc/solved-conjectures/pull/665)

For \(d>0\), put \(r=d\,h(k/d,s/d)\), including \(r=0\) outside the support. The new integer estimate bounds the absolute difference between \(108\) times the cell count and \(r^3\) by \(E_d=84d^2+2352d+21952\). With \(t_d=d^5/(108C_d)\), the absolute error in the displayed local limit is at most
\[
 \frac{E_d}{d^3}|t_d|+\left|t_d-\frac{40}{3}\right|.
\]
Both terms tend to zero independently of the cell. The factor \(40/3\) is \(1440/108\). [Integer error](Erdos722JointUnmarkedClassLevels.lean) · [Normalization](Erdos722NormalizedClassLevels.lean) · [Rank profile](Erdos722UnmarkedRankProfile.lean)

## Scope and verification

Each counted group is the full point automorphism group of a design satisfying the pinned predicate \(\mathrm{IsBlockDesign}\ 3\ 4\). Several designs can have the same group, and labelled conjugacy orbits can have different sizes. The probability above samples classes in this particular construction. The host asks for existence for every \(1\le r<k\) at sufficiently large admissible orders. Keevash proved that general existence theorem. The subspace classification and its relation to the quadrupling construction are earlier inputs. Projected-simplex density laws have a classical spline interpretation. The contribution here is the explicit uniform lattice estimate, class tail and their verification for these realized groups. [Pinned host](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/722.lean) · [Keevash](https://arxiv.org/abs/1401.3665) · [Brenner](https://doi.org/10.1016/0021-8693(67)90016-6) · [Quadrupling](https://www.moi.math.bas.bg/oc2013/a33.pdf) · [Karlin, Micchelli and Rinott](https://research.ibm.com/publications/multivariate-splines-a-probabilistic-perspective)

The DeepMind search of 29 November 2026 returned a finite Kramer–Mesner elimination and a large-systems statement. The Left to Solve entry records the existence question as research solved. The Open Math Agents branches decompose that question. The reviewed records and earlier notebook results did not state this local law. Historical priority remains unestablished. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/3700) · [Large systems](https://github.com/google-deepmind/formal-conjectures/pull/3524) · [Left to Solve](https://www.lefttosolve.com/p/Erdos722.erdos_722) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents/pull/17505)

Direct enumeration of 315,882 class codes for \(0\le d\le32\) checked every core tail, 27,865 scaled cells and 19,285 zero-profile cells. From the pinned Formal Conjectures checkout, run <code>lake env python3 "$NOTEBOOK/scripts/replay-research" Erdos722UniformUnmarkedClassLaw</code>. [Replay runner](../../../scripts/replay-research)

A second Lean 4.33.1 build compiled and kernel-replayed the 292 reachable notebook modules, the host declaration’s module and three imported Formal Conjectures modules. All 283 prerequisite objects and all nine new objects reproduced byte-for-byte. Both builds passed 16 scope, boundary and arithmetic examples. The axiom audit covered all 32 new public declarations and nine dependencies. Three declarations were axiom-free. The remaining declarations used only subsets of `propext`, `Classical.choice` and `Quot.sound`. The canonical host statement separately reports its existing `sorryAx`.
