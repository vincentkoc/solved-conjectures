# How many Steiner point groups can share the same three statistics?

Fix a maximal filling in the four-fibre Steiner quadruple construction on \(4\cdot2^d\) points, \(d\ge3\). Consider its attainable full point groups that contain every uniform translation. For each group record its order, the order of its centralizer in the entire symmetric group, and the least number of base blocks whose fillings must change to realize it. Count groups up to arbitrary permutations of the points. [Attainable groups](Erdos722LabelledGroupCoordinates.lean) · [Edit metric and preceding lower bound](Erdos722NonconjugateSteinerFamilies.lean)

**The largest number of classes sharing one triple of statistics is \(Q(d-1)\)**, where
\[
Q(n)=\#\{(u,v,w,z)\in\mathbb N^4:3u+2v+w+3z=n\}.
\]
A maximizing triple has group order \(2^{d+1}\), centralizer order \(4^{2^d}2^{2^{d-1}}\), and least edit count \(\lfloor(d+2)/2\rfloor\). This holds for every choice of the maximal gauge and block offsets. The maximum is asymptotic to \(d^3/108\). The earlier construction gave \(m+1\) classes for \(3m\le d\). [Literal class fibres, maximizing triple and limit](Erdos722SharpPointGroupMultiplicity.lean) · [Earlier unmarked census](SteinerUnmarkedPointGroups.md)

| Binary dimension \(d\) | Points | Total unmarked classes | Largest common triple |
| ---: | ---: | ---: | ---: |
| 3 | 32 | 17 | 2 |
| 4 | 64 | 33 | 4 |
| 5 | 128 | 58 | 5 |
| 6 | 256 | 97 | 7 |
| 10 | 4,096 | 489 | 23 |

## The fixed-order count

Let \(k\) be the dimension of the common intersection of the three binary axis subspaces, and let \(s\) be the sum of the three axis dimensions after quotienting by that intersection. The centralizer order determines \(k\) by strict monotonicity. The index of the point group in the maximal group is \(2^{2k+s}\), so its order then determines \(s\). A common core of positive dimension forces the least edit count to be \(\lceil(2k+s)/2\rceil\). [Reading the geometry](Erdos722ConjugacyClassStatistics.lean) · [Equivalence with the literal statistics](Erdos722IntrinsicStatisticsFibres.lean)

Write \(N=d-k\). The level with given \(k,s\) is feasible precisely when \(2s\le3N\). Then its size is \(Q(n)\) with \(n=s-3\max(0,s-N)\). In the sorted class coordinates, subtracting the compulsory part \(\max(0,s-N)\) from the relation dimension gives the four partition variables. The inverse restores the unused dimension as well. Thus \(n\le N\), giving \(Q(n)\le Q(d-1)\) when \(k>0\). Setting \(k=1,s=d-1\) attains equality. [Level bijection and count](Erdos722FixedConjugacyLevels.lean) · [Monotonicity](Erdos722ParityPartitionBound.lean)

For \(k=0\), all \(s\ne d\) also give \(n\le d-1\). At \(s=d\), the unconstrained level has size \(Q(d)\). Here the three residual axes have dimensions \(z+u,\ z+u+v,\ z+u+v+w\). Their individual rounded half-dimensions sum to the edit count. Thus twice the edit count equals \(d\) plus the number of odd axes. [Critical edit identity and global bound](Erdos722LargestFixedStatisticsLevel.lean)

Each fixed odd-axis level of positive mass \(n\) injects into *all* partitions of mass \(n-1\). For one, two or three odd axes, split \(u,v,w,z\) into halves and parity bits. Within each odd-axis level the proof matches distinct parity patterns to distinct cheaper patterns of opposite weight parity. It returns the excess after subtracting one unit to the upper gap in pairs. For zero odd axes, \(v,w\) are even. When \(w>0\), decrease \(w\). Otherwise convert a positive \(v\) into one upper-gap unit, a positive \(u\) into two upper-gap units, or a positive \(z\) into one middle-gap unit, using the first applicable case. The parity and size of the output gaps identify the inverse move. This covers the small dimensions as well. [Parity matching](Erdos722OddAxisInjections.lean) · [All-even inverse and refined bound](Erdos722ParityPartitionBound.lean)

## Counting, scope and checks

Reducing \(u,v,z\) modulo \(2,3,2\) gives twelve terms. For a residue triple \((a,b,c)\), write \(h=3a+2b+3c\). Its contribution to \(Q(n)\) is zero for \(n<h\) and otherwise \(\binom{\lfloor(n-h)/6\rfloor+3}{3}\). For \(d\ge11\) the resulting bounds are
\[
(d-11)^3\ \le\ 108Q(d-1)\ \le\ (d+17)^3.
\]
Independent enumeration of every feasible sorted axis profile through \(d=35\) agreed with the coefficient recurrence and the claimed maximizing triple in every dimension. The coefficient recurrence gives maxima 345, 2,365 and 17,430 at \(d=30,60,120\), respectively. [Twelve-term formula](Erdos722TripleRankPartitionCount.lean) · [Uniform bounds and cubic limit](Erdos722FixedMultiplicityGrowth.lean)

Every counted group is the full point automorphism group of a filling satisfying the pinned predicate \(\mathrm{IsBlockDesign}\ 3\ 4\). The host statement ranges over all \(1\le r<k\) and sufficiently large admissible orders. Keevash proved the general existence theorem. The four-fibre construction and the classification of its unmarked groups are prior inputs. Brenner treated triples of subspaces, and Zinoviev and Zinoviev studied quadrupling. Historical priority for the fixed-statistics multiplicity in this restricted family is unestablished. [Pinned host](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/722.lean) · [Keevash](https://arxiv.org/abs/1401.3665) · [Brenner](https://doi.org/10.1016/0021-8693(67)90016-6) · [Quadrupling](https://www.moi.math.bas.bg/oc2013/a33.pdf) · [Preceding classification](https://github.com/vincentkoc/solved-conjectures/pull/649)

Live searches on 29 November 2026 found DeepMind's finite Kramer–Mesner elimination and large-systems statement, the Left to Solve research-solved entry, and the Open Math Agents existence decomposition. The earlier personal result supplied a linear lower bound on the multiplicity. The live records inspected contained no exact maximum for the three statistics in this construction. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/3700) · [Large systems](https://github.com/google-deepmind/formal-conjectures/pull/3524) · [Left to Solve](https://www.lefttosolve.com/p/Erdos722.erdos_722) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents/pull/17505)

The independent Lean 4.33.1 build replayed all 283 notebook modules reachable from the published theorem, the pinned Erdős 722 host, and three imported Formal Conjectures modules. All nine new proof objects and all 274 baseline objects reproduced byte-for-byte. Both builds passed 13 host-type, boundary and numerical examples and the axiom audit of 93 new public declarations and nine imported declarations. Eighteen declarations were axiom-free. The others used subsets of `propext`, `Classical.choice` and `Quot.sound`. The host theorem separately reports `sorryAx`. From the pinned Formal Conjectures checkout run `lake env python3 "$NOTEBOOK/scripts/replay-research" Erdos722SharpPointGroupMultiplicity`. [Replay runner](../../../scripts/replay-research)
