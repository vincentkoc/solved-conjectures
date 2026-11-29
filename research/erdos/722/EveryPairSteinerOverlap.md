# Every pair of quadratic Steiner refinements has near-critical overlap

Let \(d\ge32\), \(q=4^d\), \(v=q^2+1\), \(k=\lfloor\log_2 d\rfloor-4\), and \(1\le a\le k\). Put \(C=\binom{q-2}{2}\) and \(\varepsilon=32\sqrt{ad/q}\). There is a common carrier design \(A=S(3,q+1,v)\) and a family \(F\) of at least \(2^{16adq^2}\) ordinary Steiner systems \(S(3,5,v)\). Each has \(B=\binom v3/10\) blocks. For **every** ordered pair of distinct members \(H,K\) and every point permutation \(g\) preserving the carrier design,
\[
 (1-\varepsilon)\frac B C < |H\cap gK|
       < \frac a k\,\frac{4096d}{q^2}\,B.
\]
Every such intersection contains a block. The identity is included. The relative error is at most \(1/2\) throughout the stated range and tends to zero for every admissible choice of \(a=a(d)\). The upper inequality holds for all point permutations. [Every-pair theorem](Erdos722CanonicalEveryPairOverlap.lean) · [Uniform error](Erdos722VanishingSupportError.lean)

The previous family-size tradeoff forced one pair to exceed \(B/C\) in the identity labelling. The construction here retains that strict witness, family size and all-permutation upper bound, while controlling the lower overlap of every pair. The lower estimate extends to arbitrary point permutations in a support-sensitive form. Write \(\mathcal U=\bigcup_{P\in A}\binom P5\) and \(T=gK\). Then
\[
    |H\cap T|>\frac{|\mathcal U\cap T|}{C}-\varepsilon\frac B C.
\]
This also gives the full lower bound whenever all the blocks of \(gK\) lie in \(\mathcal U\). The statement uses the pinned host predicate for both designs. Its orders \(q^2+1\) and fixed \((r,k_{\rm block})=(3,5)\) form a specialization of the parent’s eventual all-admissible-order assertion. Keevash proved the general existence theorem. [Exact quantifiers and support](Erdos722EveryPairSteinerOverlap.lean) · [Carrier-preserving action](Erdos722CarrierPreservingPairs.lean) · [Previous tradeoff](https://github.com/vincentkoc/solved-conjectures/pull/708) · [Pinned Erdős 722](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/722.lean) · [Keevash](https://arxiv.org/abs/1401.3665)

## The second local hit

Independently permute a fixed local design on each carrier. Pull the target blocks back along the carrier embedding. This gives a partial design \(T_j\) with at most one block through any triple. If \(Z_j\) counts the matches on carrier \(j\), then \(\mu_j=\mathbb E Z_j=|T_j|/C\), and disjointness of carrier block pools gives \(\sum_j\mu_j=|\mathcal U\cap T|/C\). [Supported targets](Erdos722SupportedCarrierTargets.lean)

For general local strength \(t\), block size \(b\) and carrier size \(m\), fix two distinct source blocks and condition on the images of the individual points of the first block. The shared \(s<t\) points now have fixed images. Each successful image of the second block uses a tail of \(b-s\) points in the fresh complement of size \(m-b\). No two such tails share a \((t-s)\)-subset. Counting these subsets bounds the conditional probability by \(1/P\), with \(P=\binom{m-b-t}{b-t}>0\). The argument allows the source blocks to intersect. If the local pattern has \(A_0\) blocks, the diagonal and off-diagonal terms give
\[
    \mathbb E Z_j^2\le (1+A_0/P)\mu_j.
\]
[Conditioning on the common points](Erdos722CommonCoreExposure.lean) · [Tail capacity](Erdos722ConditionalCoreCapacity.lean) · [Two-block probability](Erdos722TwoBlockHitBound.lean) · [Local moments](Erdos722LocalOverlapMoments.lean)

The negative exponential moment factors over the carriers. Bounding \(e^{-x}\) by \(1-x+x^2\) gives a lower-deviation probability at most \(\exp(-\varepsilon^2\mu_{\max}/(4K))\), where \(K=1+A_0/P\) and \(\mu_{\max}=B/C\). In the quadratic tower \(\mu_{\max}/(4K)\ge q(q^2+1)/20\). This pays for every point permutation and the requested family size. [Lower tail](Erdos722SupportedOverlapTail.lean) · [Optimization](Erdos722SteinerLowerDeviation.lean) · [Quadratic exponent](Erdos722QuadraticLowerExponent.lean) · [Permutation cost](Erdos722LowerPackingQuarter.lean)

The support-sensitive bad-pair relation is directed. Inside every remaining set of words, the sum of incoming degrees equals the sum of outgoing degrees. An outgoing bound \(D\) therefore gives a vertex of incoming degree at most \(D\). Selecting it removes at most \(2D\) words. This enforces both ordered directions and retains the full exponent after paying for the established upper tail. [Directed selection](Erdos722DirectedOverlapPacking.lean) · [Two-sided design packing](Erdos722TwoSidedDesignPacking.lean) · [Model specialization](Erdos722QuadraticOverlapBand.lean)

## Comparison and checks

The underlying designs come from Witt’s spherical geometries. The orbit-packing method follows Gilbert. Bollobás and Scott study intersections of hypergraphs under point permutations. The quantitative contribution here concerns all ordered pairs in a single family of exact designs, with the lower estimate adapted to the carrier support. Historical priority for this bound is unestablished. [Spherical geometries](https://doi.org/10.1007/s10623-026-01888-w) · [Gilbert](https://doi.org/10.1002/j.1538-7305.1952.tb01393.x) · [Bollobás and Scott](https://arxiv.org/abs/1408.6348)

The DeepMind issue and PR indices, Left to Solve and Open Math Agents were checked for the parent statement and the every-pair estimate. The listed reductions address existence or admissibility. [DeepMind formalization](https://github.com/google-deepmind/formal-conjectures/pull/5495) · [Large Steiner systems](https://github.com/google-deepmind/formal-conjectures/pull/3524) · [Left to Solve](https://www.lefttosolve.com/api/solved) · [OMA reduction](https://github.com/lefttosolve2/open-math-agents/pull/17505)

An independent finite calculation enumerated all \(7!\) point permutations of the Fano plane against four complete or partial targets. A second calculation constructed the 68 blocks on the projective line over \(\mathbb F_{16}\) and checked the moment inequalities by exact intersection counts for 72 targets. The numbers of ordered distinct block pairs meeting in zero, one and two points were 816, 1,020 and 2,720. The largest observed second-moment to mean ratio was 2, against the proved bound \(26/9\).

From the pinned Lean 4.33.1 checkout with `NOTEBOOK` pointing at this notebook, run the following command.

```sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Erdos722CanonicalEveryPairOverlap
```

The clean replay compiled 67 notebook modules and kernel-checked every object under its exact name. All 20 new objects matched the strict development builds byte for byte. The 46 new public declarations and five earlier comparison declarations used only `propext`, `Classical.choice` and `Quot.sound`. Eleven typed comparisons checked the master and ordinary design predicates, quantifiers, support, strict witness, parameter range and vanishing error. Four pinned host modules were separately rebuilt and replayed. Only the canonical host statement in the scope audit retained its existing `sorryAx`.
