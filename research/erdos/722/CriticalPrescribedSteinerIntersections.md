# Critical Steiner intersections with prescribed point labels

Fix two Steiner systems $D,K$ of type $S(t,2t,v)$, $t\ge1$. Prescribe a point labelling $f$ on a set $U$ of $u$ points, and let $b$ be the number of source blocks contained in $U$ whose prescribed images belong to $K$. For every $j$ with
$$
 C(t)(u+j+1)^t<v
$$
there is a permutation agreeing with $f$ on $U$ whose image of $D$ has **exactly $b+j$ blocks in common with $K$**. Each of the $j$ new common blocks is disjoint from the other new blocks and from $f(U)$. The prescribed common blocks may intersect. Lean specifies $f$ as a permutation and constrains its restriction to $U$. Any injection from $U$ to the same finite point set extends to such a permutation. [Polynomial interval](Erdos722CriticalPolynomialInterval.lean) · [Exact finite conditions](Erdos722CriticalSeededSpectrum.lean)

For every $a\ge0$ put $v=5^{3a+16}+1$. Witt's projective sublines supply an $S(3,6,v)$. **Every prescribed pair** of six-point-block systems on these $v$ points realizes every $0\le j<5^a$ with pairwise disjoint common blocks. If point labels on $U$ have already been chosen, every $j$ with $|U|+j<5^a$ can be added to their forced intersection count. Here $C(3)=79\,484\,682\,672<5^{16}$. [Six-point family](Erdos722SixPointCriticalInterval.lean) · [Witt subline construction](../Erdos722ProjectiveSublines.lean)

## Counting completions

For $k=2t$ put $P=4^k k!$ and $B=P\binom kt$. The proof uses
$$
 C(t)=16t^2+B(k+k^{t+1})+8k^2+4P((t-1)k+k^t).
$$
Start by choosing $j$ more disjoint matched blocks away from the previously labelled points. The construction keeps the old point map and controls every newly contained source block. It works for $2t\le k+1$. Put $m=u+kj$ for the enlarged domain size. The placement condition is $B(m+k\binom mt)<v$. [Seeded placement](Erdos722SeededBlockPlacement.lean) · [Single polynomial cutoff](Erdos722CriticalSeedCost.lean)

A uniformly chosen completion of the enlarged point map can introduce other common blocks. Sort the source blocks by the number of prescribed points they contain. For rank zero, $8mk\le v$ leaves at least $7/8$ of all $k$-subsets available. For $16t^2\le v$, the earlier critical mean bounds the product of the two block counts by $(9/16)\binom vk$. Thus rank zero costs at most $3/4$ of the completions. For each $1\le r<t$, retaining $m^r$ in the incidence count bounds the expected number of hits by $Pm/v$. At rank at least $t$, there are at most $\binom mt$ source blocks to test. Each partly prescribed block costs at most $P/v$. These bounds leave a completion with exactly the forced common blocks if $4P((t-1)m+\binom mt)<v$. [Free subsets](Erdos722CriticalFreeChoices.lean) · [Zero rank](Erdos722CriticalZeroRank.lean) · [Positive ranks](Erdos722CriticalPositiveRanks.lean) · [Combined bound](Erdos722CriticalExtensionBudget.lean) · [Exact completion](Erdos722CriticalPartialCompletion.lean)

For a small diagnostic, take the same perfect matching on eight points as source and target and fix the two labels of one edge. Of the $6!=720$ completions, exactly 384 give one common edge, 288 give two, and 48 give four. Three is impossible because the two remaining points must also form a common edge. This illustrates the role of room for the free labels.

## Scope and attribution

The notebook's critical Poisson result controls a prescribed atom when the order times its Poisson mass exceeds a constant. The earlier polynomial interval for pairwise disjoint common blocks required $k>2t$. The present proof reaches a polynomial interval at $k=2t$ while extending a partial point prescription. Classical packing results of Teirlinck and Alon treat disjoint copies of prescribed designs. Kramer and Mesner studied intersections among particular Steiner systems. [Critical Poisson estimate](CriticalSteinerOverlap.md) · [Earlier supercritical construction](PrescribedDisjointSteinerSpectrum.md) · [Alon](https://web.math.princeton.edu/~nalon/PDFS/design.pdf) · [Kramer and Mesner](https://doi.org/10.1016/0097-3165(74)90054-5)

The pinned problem asks for existence at every sufficiently large admissible order. The general intersection theorem assumes two designs. The six-point specialization supplies actual designs on the stated infinite sequence. The live LTS records concern three divisibility steps. DeepMind's predicate PR and the OMA reduction concern the existence question. [Pinned Erdős 722](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/722.lean) · [Predicate PR](https://github.com/google-deepmind/formal-conjectures/pull/5495) · [OMA reduction](https://github.com/lefttosolve2/open-math-agents/issues/17505) · [LTS entry](https://lefttosolve.com/p/Erdos722.erdos_722)

## Verification

Lean 4.33.1 rebuilt all 77 notebook modules from source. Each object passed a separate kernel replay. The audit covers all 20 public declarations from the 10 new modules, four earlier declarations and eight comparison fixtures. The fixtures expand the host existence statement, common-block cardinality, prescribed labels, six-point family and numeric constant. The new proof uses only a subset of `propext`, `Classical.choice` and `Quot.sound`. [Notebook replay command](../../README.md#replay)
