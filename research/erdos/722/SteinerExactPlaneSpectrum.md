# Exact index-four intersections for fixed-path Steiner quadruple systems

Let $n=2^d$ with $d\ge3$. Choose any filling $a$ of the four-fibre path construction on $4n$ labelled points whose full point automorphism group $G$ has maximum order $4^{d+1}$. Write $A$ for the number of index-four subgroups of $G$. Write $R$ for the number of these subgroups which equal $G\cap\operatorname{Aut}(b)$ for at least one filling $b$ of the same path. All the transversal tables of $b$ may vary. [Definitions of the two finite sets](Erdos722LabelledPlaneCensus.lean)

\[
  6A=(4n^2-1)(4n^2-2),\qquad
  2R=5n^3+15n^2-30n+12.
\]

Consequently $(2n)R/A\to15/8$, even when the maximal filling is chosen independently in each dimension. The exact count replaces the notebook’s earlier two-sided estimate and proves its computational prediction at 32 points. [Exact spectrum](Erdos722SteinerExactPlaneSpectrum.lean) · [leading constant](Erdos722SteinerPlaneShareConstant.lean) · [previous estimate and enumeration](https://github.com/vincentkoc/solved-conjectures/pull/556)

| Labelled points | Index-four subgroups $A$ | Attainable intersections $R$ |
| ---: | ---: | ---: |
| 32 | 10,795 | 1,646 |
| 64 | 174,251 | 11,926 |

## Which subgroups occur

In binary coordinates, the motion parameters are affine functions on the base cube with values in the fibre $V=\mathbb F_2^2$. An index-four subgroup is the kernel of two independent binary characters. There are three nonzero characters vanishing on that kernel. Call a character *simple* if its coefficients all annihilate the same nonzero fibre direction. Equivalently, every nonzero coefficient has the same colour in $V$. Put $N=2n$. The attainable subgroups fall into the following disjoint classes. [Subgroup partition](Erdos722ReachablePlanePartition.lean)

| Class | Number | How the subgroup identifies its data |
| --- | ---: | --- |
| One local kernel with three independent scalar probes | $60\,n(n-1)(n-2)/24$ | Testing a scalar field in both fibre directions recovers all four sites of a unique block. Each block supplies 60 distinct kernels of this kind. [Block recovery](Erdos722PlaneBlockDetectors.lean) · [count](Erdos722SixtyLocalBlockCuts.lean) |
| A two-site relation | $n(n-1)$ | For distinct sites $x,y$, impose $v(x)=C v(y)$ with $C(s,t)=(t,s+t)$. The scalar tests recover the unordered pair. Independent interpolation at the two sites distinguishes its two orientations. [Pair recovery](Erdos722CyclePairRecovery.lean) · [count](Erdos722DirectedPairSubgroups.lean) |
| At least two simple annihilating characters | $7(N-1)(N-2)/2+(N-1)$ | The two equations can always be placed on different blocks. Two simple characters have simple sum exactly when their colours or their supports agree. The subgroup has six ordered simple presentations if all three characters are simple, and two otherwise. [Placement](Erdos722TwoSimpleBlockCuts.lean) · [sum criterion](Erdos722BinarySimplePartners.lean) · [fibre count](Erdos722SimplePlaneFibreCount.lean) |

## Why the list is exhaustive

Take a surjection from the motion space onto $V$ with kernel $K$. Each block period condition containing $K$ descends to a subgroup of $V$. Their intersection is zero precisely when one descends to zero or two descend to distinct lines. In the former case, one block reads the whole index-four quotient. In the latter, two different blocks read binary equations. Conversely, the local constructions for the chosen blocks, with sum tables on the others, give a filling with the prescribed intersection. [Compression lemma](Erdos722TwoBlockKernelCompression.lean) · [necessary and sufficient certificate](Erdos722PlaneKernelCertificates.lean) · [transfer to labelled automorphisms](Erdos722CertifiedPointGroupSpectrum.lean)

On one block let $P:V^3\to V$ be surjective. The defect of a ternary Latin operation $q$ is $q(x,y,z)+x+y+z$. If its translation periods contain $\ker P$, it factors through $P$. After subtracting its value at zero, the quotient function has only three nonzero input sites to inspect. When their three values have nonzero sum, that sum is a direction killed by $P$ on every input axis. Otherwise the normalized function is additive. Exact kernel equality in the additive case requires an invertible output map $L$ for which $LP$ has no nonzero fixed displacement on any input axis. Both alternatives have explicit Latin tables. [Factorization](Erdos722PlaneDefectAlternative.lean) · [construction and equivalence](Erdos722ExactLocalPlanePeriods.lean)

There are six possible invertible $L$ and three nonzero fibre directions. Testing these nine conditions on ordered mask representatives gives exactly 208 attainable kernels among the 651 actual index-four subgroups of $V^3$. Of those 208, 60 recover an entire block, 12 give its directed site pairs, and 136 have at least two simple characters. The last class may identify subgroups across several blocks, which is why its count uses global characters. [Actual local subgroups](Erdos722LocalLatinSubgroupCensus.lean) · [local type partition](Erdos722LocalPlanePartition.lean) · [directed codes](Erdos722DirectedCycleKernels.lean)

## Sources and scope

Zinoviev and Zinoviev’s Construction II supplies the four-fibre framework. Krotov and Potapov classify the order-four quasigroups, and McKay and Wanless enumerate small Latin hypercubes. This result counts a different object, the common labelled point subgroups at a maximal centre while the transversal tables vary. Historical priority for the resulting polynomial is unestablished. [Construction II](https://www.moi.math.bas.bg/oc2013/a33.pdf) · [Krotov and Potapov](https://arxiv.org/abs/math/0701519) · [McKay and Wanless](https://users.monash.edu.au/~iwanless/papers/hypercubesSIAM.pdf)

In the pinned DeepMind statement, $r,k$ range over all $1\le r<k$ and sufficiently large admissible orders. Here $(r,k)=(3,4)$ and the orders are $4\cdot2^d$. The theorem proves the host’s exact block-design predicate and the subgroup count for the fixed-path family. Keevash proved the general mathematical existence theorem. The OMA entries address existence. DeepMind’s related automorphism issue concerns the different parameters $S(6,7,23)$. [Pinned statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/722.lean) · [Keevash](https://arxiv.org/abs/1401.3665) · [Left to Solve](https://www.lefttosolve.com/p/Erdos722.erdos_722) · [DeepMind’s automorphism issue](https://github.com/google-deepmind/formal-conjectures/issues/3700) · [Open Math Agents R1](https://github.com/lefttosolve2/open-math-agents/pull/17505)

The 31 new modules compiled twice with warnings treated as errors and byte-identical objects. The exact-name kernel replay covers 233 notebook modules. An audit of all 190 public declarations, including the four decidability instances, found seven axiom-free. The others use only a subset of `propext`, `Classical.choice` and `Quot.sound`. The host audit checked 27 signatures, predicates and parameter cases. From the pinned Lake environment, run the [notebook replay script](../../../scripts/replay-research) with entry module `Erdos722SteinerPlaneShareConstant`.
