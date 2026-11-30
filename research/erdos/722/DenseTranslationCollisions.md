# Translation collisions in randomly labelled Steiner designs

Take any Steiner design $S(r,k,v)$ with $2\le r<k\le 2r$, any group $G$ of order $v$, and a uniformly chosen bijection $e$ from the points to $G$. Let $W(e)$ count unordered pairs of **disjoint** blocks such that the image of one is a right translate of the image of the other. Each pair contributes one, even when several group elements give the translation. Then
$$
   \frac{W(e)}{v^{2r+1-k}}
       \ \longrightarrow\ \frac{((k-r)!)^2}{2k!}
   \qquad\text{in probability}.
$$
The convergence is uniform in both the design and the group. For every tolerance $\eta>0$ and exceptional fraction $\delta>0$, one threshold for $v$ works for every prescribed design and group at the fixed $r,k$. The fraction of bijections for which all $v$ regular translates have pairwise disjoint block families tends uniformly to zero. When $k=r+1$ and $v\ge k$, at most $v-r$ block-disjoint designs fit on the point set, since a fixed $r$-set has only $v-r$ one-point extensions. Thus a full orbit is impossible in this subcase even deterministically. The collision law still counts disjoint translated pairs. For $k\ge r+2$ the rarity estimate alone gives no existence criterion for an individual order. [Canonical law on actual bijections](Erdos722DenseCanonicalCollisionLaw.lean) · [Unordered-pair count](Erdos722DenseLabelledCollisionCount.lean) · [Regular packing probability](Erdos722DenseRegularPackingRarity.lean)

| Prescribed design | Admissible large orders | Typical number of disjoint translated block pairs |
| --- | --- | --- |
| $S(2,3,v)$ | $v\equiv1,3\pmod6$ | $v^2/12$ |
| $S(2,4,v)$ | $v\equiv1,4\pmod{12}$ | $v/12$ |
| $S(3,4,v)$ | $v\equiv2,4\pmod6$ | $v^3/48$ |

Each row includes existence of a design on the stated orders, concentration for every such design and group, and vanishing probability of a fully block-disjoint regular orbit. The construction inputs are Hanani’s four-point pair and quadruple spectra. Deriving at a point of a quadruple system on $v+1$ points supplies the triple system on $v$ points. [Three specializations](Erdos722DensePairDesignExamples.lean) · [Four-point pair designs](../Erdos722HananiFour.lean) · [Quadruple spectrum](Erdos722QuadrupleSpectrum.lean) · [Derived design](Erdos722DerivedAffine.lean)

## Partial families and the second moment

The group-point theorem allows any family $D$ of $k$-sets in which distinct members meet in fewer than $r$ points. If $\alpha=|D|\binom{k}{r}/\binom{v}{r}$, the comparison value for $W/v^{2r+1-k}$ is $\alpha^2((k-r)!)^2/(2k!)$. This comparison is uniform even when the coverage changes with $v$ or is zero. For a full design the canonical flag count gives $\alpha=1$. [Uniform law](Erdos722DenseTranslationConcentration.lean) · [Mean approximation](Erdos722DenseUniformPairMean.lean)

Choose one orientation of each disjoint source pair, forming a set $P$. Let $T$ be the ordered pairs of disjoint $k$-sets in $G$ related by a right translation. For $v\ge8k$, put
$$
  M=\binom vk\binom{v-k}k,\quad
  N=\binom{v-2k}k\binom{v-3k}k,\quad
  C=(k+1)^2\,2^{4k}\,k!\,2^{2k}\,v^{2r-k}.
$$
For a uniform permutation of the group points the finite moment bounds are
$$
  \mathbb E W=\frac{|P||T|}{M},\qquad
  N\mathbb E W^2\le (NC+|P||T|)\mathbb E W .
$$
Fix a source pair and expose the images of its $2k$ points. On the complement, the remaining permutation is uniform and the orbit of each untouched ordered pair has exactly $N$ elements. For pairs meeting the exposed points in $a,b$ positions, the pointwise extension count and the partial-design incidence bound together give at most order $v^{2r-k}$ for the conditional sum. This includes pairs entirely inside the exposed set. Counting ordered-pair targets allows periodic blocks and elements of order two in $G$. [Complement parametrization](Erdos722ComplementPermutationFibre.lean) · [Untouched orbit](Erdos722DenseOutsidePairImages.lean) · [Touching pairs](Erdos722DenseConditionalContacts.lean) · [Finite moments](Erdos722DenseGlobalSecondMoment.lean) · [Periodic blocks](Erdos722DensePeriodicBlockBound.lean)

With $y=v^{2r+1-k}$ and $\mu=\mathbb E(W/y)$ this gives
$$
  \operatorname{Var}(W/y)\le
    \mu^2(M/N-1)+(C/y)\mu.
$$
The orbit ratio tends to one, $C/y$ tends to zero and the normalized mean stays uniformly bounded. The variance estimate and the finite-sample Chebyshev bound yield the stated concentration. Transport along any reference bijection gives the same physical unordered-pair count on the original point set. [Variance estimate](Erdos722DenseCollisionVariance.lean) · [Uniform variance bound](Erdos722DenseVarianceEnvelope.lean) · [Labelling transport](Erdos722DenseLabellingTransport.lean)

## Sources and scope

The pinned Erdős 722 declaration asks for existence under the binomial divisibilities. Keevash proved the general existence theorem. Hanani proved the two four-point spectra used in the examples. Here the design is prescribed and the quantity studied is the number of collisions under a random labelling. Earlier notebook results give a Poisson law at $k=2r+1$ and an involution-dependent law at $k=2r+2$. The present range has a growing collision count and its normalization depends on both $r$ and $k$. Bender and Canfield studied common edges of randomly embedded graphs, and Lu and Székely treated events in the space of random injections. The formal proof here uses exact finite permutation moments. [Pinned statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/722.lean) · [Keevash](https://arxiv.org/abs/1401.3665) · [Hanani on quadruple systems](https://doi.org/10.4153/CJM-1960-013-3) · [Hanani on pair designs](https://doi.org/10.1214/aoms/1177705047) · [Odd-size Poisson law](https://github.com/vincentkoc/solved-conjectures/pull/968) · [Even-size boundary law](https://github.com/vincentkoc/solved-conjectures/pull/945) · [Bender and Canfield](https://mathweb.ucsd.edu/~ebender/reprints/104.pdf) · [Lu and Székely](https://people.math.sc.edu/lu/papers/randinj.pdf)

The DeepMind source PR and the inspected Left to Solve and Open Math Agents reductions concern the existence problem. The searches of those repositories and the personal notebook found no matching concentration theorem for a prescribed design throughout $r<k\le2r$. [Source PR](https://github.com/google-deepmind/formal-conjectures/pull/5495) · [Left to Solve](https://lefttosolve.com/p/Erdos722.erdos_722) · [OMA reduction](https://github.com/lefttosolve2/open-math-agents/pull/17505)

Lean 4.33.1 kernel-replayed all 185 notebook modules across 270 direct notebook imports. A clean independent build reproduced all 25 new objects byte for byte. It also compiled 19 existing prerequisites. The other 141 inputs matched their earlier independent objects, sources and dependency hashes before fresh kernel replay. The axiom audit covered 76 new public declarations, 11 prerequisites and the pinned source statement. Twelve typed examples checked the canonical quantifiers, physical count, packing condition, constants, empty family and other endpoint cases. Only the original host existence declaration carries its placeholder axiom. The replay verified 282 host source blobs and their qualified objects against the [Formal Conjectures pin](https://github.com/google-deepmind/formal-conjectures/tree/f606af160664c5a10952e9a957b100a1cd45bbeb) and used [the pinned mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474).
