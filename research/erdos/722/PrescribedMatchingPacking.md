# Block-disjoint Steiner copies from point matchings

Let $D$ be a prescribed Steiner system $S(r,2r,v)$ with fixed $r\ge2$ and $v$ even. Choose a perfect matching of the $v$ points uniformly, and let $p$ exchange its matched pairs. Uniformly over all such designs, the probability that $D$ and $pD$ have disjoint block families tends to
$$
\exp\!\left(-\frac1{2^r}-\frac{1}{2\binom{2r}{r}}\right).
$$
The same probability is obtained by fixing any fixed-point-free involution and choosing a uniform labelling of $D$. Every sufficiently large prescribed design at an even order therefore has a block-disjoint copy exchanged with it by an involution. [Canonical theorem](Erdos722CanonicalMatchingPacking.lean) · [Uniform matching identity](Erdos722InvolutionOrbitCoordinates.lean)

| Canonical family | Orders with checked existence | Limiting fraction of all perfect matchings |
| --- | --- | --- |
| $S(2,4,v)$ | All sufficiently large $v\equiv4\pmod{12}$ | $e^{-1/3}$ |
| $S(3,6,v)$ | $v=5^d+1$ as $d\to\infty$ | $e^{-3/20}$ |

The existence inputs are Hanani's four-point spectrum and Witt's projective subfield lines. The probability estimates apply to every design of the indicated parameters at those orders. [Four-point existence](../Erdos722HananiFour.lean) · [Subfield-line construction](../Erdos722ProjectiveSublines.lean) · [Canonical specializations](Erdos722CanonicalMatchingPacking.lean)

## What the Poisson variable counts

The proof also treats a partial design of uniform block size $2r$, with distinct blocks meeting in fewer than $r$ points. Write $\alpha=|D|\binom{2r}{r}/\binom vr$. Randomly label the family by a group of order $v$ and fix one group element of order two. Let $N$ count each block fixed by that shift once, and each unordered pair of *disjoint* blocks exchanged by it once. The $\ell^1$ distance from the law of $N$ to Poisson with mean
$$\alpha 2^{-r}+\frac{\alpha^2}{2\binom{2r}{r}}$$
has a bound depending only on $v,r$ that vanishes for each fixed $r\ge2$. No limiting value of $\alpha$ is required. In particular an exchanged pair contributes one to $N$ and two to the number of common blocks. [Mean estimate](Erdos722InvolutionBoundaryMeans.lean) · [Uniform law](Erdos722InvolutionRateLimits.lean)

A fixed block is a union of $r$ matching edges. For a disjoint exchanged pair, its first image determines the second under the prescribed shift, and the source orientation counts the pair once. To control dependence, the proof forces either type of mark and uses the same total statistic in both size-bias identities. Exposing the support of the mark leaves an extra factor $1/v$ in the number of proper contacts. Two distinct winners cannot have nested supports. These estimates give the Poisson recurrence with a vanishing error. [Pinned incidences](Erdos722PinnedInvolutionIncidences.lean) · [Winning supports](Erdos722InvolutionMarkedWins.lean) · [Finite recurrence](Erdos722InvolutionMixtureLaw.lean)

An exchanged pair of distinct intersecting blocks has an invariant intersection. At each intersection size $1\le i<r$, a target pair is determined by the fixed intersection and the unshared part of its first block. The resulting contribution to the expected count tends to zero. This is the additional step needed to pass from the zero atom to block-disjointness. [Intersection census](Erdos722PrescribedShiftOverlapCensus.lean) · [Zero-atom comparison](Erdos722InvolutionAtomLimits.lean) · [Disjoint-copy probability](Erdos722InvolutionPackingLaw.lean)

## Scope and sources

The pinned host asks for existence from divisibility for every $1\le r<k$ and all sufficiently large orders. The general matching result assumes a canonical input $D.\mathrm{IsBlockDesign}\ r\ (2r)$. The two displayed families include separate unconditional existence proofs. The general host theorem is used only for the external scope comparison. [Pinned Erdős 722](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/722.lean)

The earlier notebook counted block-disjoint copies under every element of a regular group simultaneously, and counted collisions summed over translations. Here one point matching is prescribed or sampled, the block size sits at $k=2r$, and both collision types have nonzero limiting means for full designs. For unrestricted permutations, the notebook also proves a critical overlap law and constructs permutations realizing prescribed intersection counts. Requiring the point permutation itself to be a perfect matching adds invariant blocks and forces exchanged blocks to occur in pairs. [Unrestricted critical overlap](CriticalSteinerOverlap.md) · [Prescribed intersection counts](https://github.com/vincentkoc/solved-conjectures/pull/771)

Classical intersection spectra for small Steiner systems concern a different distribution on copies. Historical priority for this asymptotic matching law is unestablished. [All-shift even boundary](https://github.com/vincentkoc/solved-conjectures/pull/945) · [All-shift odd boundary](https://github.com/vincentkoc/solved-conjectures/pull/968) · [Dense translation count](https://github.com/vincentkoc/solved-conjectures/pull/988) · [Classical intersection spectra](https://doi.org/10.1016/0097-3165%2874%2990054-5)

## Verification

Lean 4.33.1 kernel-replayed all 188 notebook modules across 296 direct notebook imports. A clean independent build reproduced all 35 new objects byte for byte. It also compiled 0 existing prerequisites. The other 153 inputs matched their earlier independent objects, sources and dependency hashes before fresh kernel replay. The axiom audit covered 150 new public declarations, 13 prerequisites and the pinned source statement. Thirteen typed examples checked the pinned quantifiers, disjoint-copy event, matching measure, intensities, and canonical specializations. Only the original host existence declaration carries its placeholder axiom. The replay verified 282 host source blobs and their qualified objects against the [Formal Conjectures pin](https://github.com/google-deepmind/formal-conjectures/tree/f606af160664c5a10952e9a957b100a1cd45bbeb) and used [the pinned mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474).
