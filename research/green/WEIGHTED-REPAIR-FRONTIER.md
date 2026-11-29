# When a weighted repair can match the cyclic two-basis benchmark

On every cyclic group of order \(M\le195\), a weighted anchored repair with cost \(T\le18\sqrt{M/130}\) yields a strict two-basis **on the same group** with at most \(\lfloor T\rfloor\) labels. A search for a better coefficient in this range can therefore search strict seeds directly. At every order, more than \(64/65\) of the residues must already be covered before using any radix greater than one. The benchmark comes from the notebook's strict 18-label seed modulo 130, identified with the order-130 graph in Lewis's table 5. [Same-order theorem](Green33SameOrderRepair.lean) · [Density estimate](Green33WeightedRepairFrontier.lean) · [Strict seed and attribution](QUARTIC-SEED.md) · [Lewis, table 5](https://arxiv.org/pdf/1506.02844#page=14)

**At order 130 the minimum weighted cost is exactly 18.** If a certificate had cost below 18, rounding would give a strict seed with \(k\le17\). The notebook's cyclic strict-order bound requires \(260+2k\le k^2+4\). For \(k\le17\) this forces \(256\le15k\le255\). The published seed attains cost 18 with unit widths and no short labels. This minimum ranges over every choice of seed, short sites, widths and radices on the quotient. The earlier fiber theorem treats all ordinary bases supported above the eighteen specified labels. [Exact minimum](Green33Order130RepairMinimum.lean) · [Strict-order bound](Green33CyclicSeedFibers.lean) · [18-label seed](Green33QuarticSeed.lean) · [Fixed-support theorem](FORCED-SEED-FIBERS.md)

## What the weights pay for

Write \(A,L\subseteq\mathbb Z/M\mathbb Z\) for the long and short labels. Give each long label a width \(b_a\ge1\) and each short label a positive radix \(d_u\). Every residue outside the distinct sums \(A\mathbin{\dot+}A\) must have a representation \(a+u\) with \(d_u\le b_a\). The cost in the anchored lifting theorem is \(T=\sum_A b_a+\sum_L 1/d_u\). Define \(U=\{u\in L:d_u=1\}\), \(K=|A|+|U|\), and let \(e\) count residues outside \((A\mathbin{\dot+}A)\cup(A+U)\). The mixed sum permits \(a=u\). A label in both \(A\) and \(U\) counts twice in \(K\). [Weighted lifting theorem](Green33WeightedRepairCertificate.lean) · [Construction and scope](ANCHORED-RADIX-REPAIR.md) · [Definitions](Green33RepairCoreRows.lean)

For a nonempty seed the following finite inequalities hold.
\[
 K\le T,\qquad 2e\le (T-K)^2,\qquad 4e\le T^2,\qquad 2(M-e)<K^2.
\]
Set \(X=\sum_A(b_a-1)\) and \(Y=\sum_{d_u\ge2}1/d_u\), so \(T-K=X+Y\). Every residual row uses a pair with \(b_a\ge d_u\ge2\). Such a pair contributes at least one to each of the sums with summands \(2(b_a-1)/d_u\) and \(b_a/d_u\). Counting the pairs, then using the arithmetic–geometric mean inequality, gives both cost bounds. The last inequality counts distinct long pairs and mixed unit pairs. [Pair charges](Green33WeightedPairCharges.lean) · [Residual count](Green33RepairCoreRows.lean) · [Finite bounds](Green33WeightedRepairFrontier.lean)

At \(65T^2\le162M\) these inequalities give \(65e<M\). Indeed, writing \(P=T-K\), they give \(65KP<16M\) and \(4e(M-e)\le K^2P^2\). If \(65e\ge M\), the bound \(4e\le T^2\) also gives \(65e\le64M\), whence \((65e-M)(64M-65e)\ge0\), contradicting the product bound. More quantitatively, if \(\delta=T^2/M-2\), then
\[
 \frac eM < \frac{65}{1024}\,\delta^2 .
\]
This follows by squaring \(2KP<T^2-2M\) and using \(M-e>64M/65\). [Benchmark cutoff](Green33RepairRecordCutoff.lean) · [Quadratic deficit bound](Green33WeightedRepairFrontier.lean)

## Completing the seed at the original order

Put \(B=A\cup U\). Every baseline row missing from \(B\mathbin{\dot+}B\) must be a double of a label in \(A\cap U\). Merging the two label sets thus pays for all lost diagonals. Whenever \(|B|\ge3\), each missing strict sum \(z\) can be supplied with one extra label. Choose \(w\in B\) with \(2w\ne z\) and add \(z-w\). This choice works at even orders as well, since the doubling map on a cyclic group has fibers of size at most two. The total size is at most \(K+e\). [Diagonal accounting and completion](Green33StrictHoleCompletion.lean)

A benchmark-matching certificate always has \(|B|\ge3\). Otherwise its baseline has at most three ordinary sums. The density bound then forces \(M\le3\), for which the integer \(K\) cannot satisfy \(2M<K^2\le162M/65\). For \(M\le195\) the same density bound gives \(e\le2\), hence \(e^2\le2e\le(T-K)^2\) and \(K+e\le T\). The threshold 195 is the range proved by this rounding argument. For \(1\le M\le195\), put \(k=\lfloor\sqrt{162M/65}\rfloor\). The necessary tests \(k\ge3\) and \(2M+2k\le k^2+4\) alone exclude 68 of the 195 orders. [Small supports](Green33RecordCoreSize.lean) · [Same-order completion](Green33SameOrderRepair.lean)

## Equality in the residual cost bound

For every integer \(m\ge2\), take \(M=2m^2+2m-3\), \(A=\{0,\ldots,m-1\}\), and the \(2m\) short sites \(2m-2+jm\) for \(0\le j<2m\). Use width two at every long site and radix two at every short site. The strict sums of \(A\) run from 1 to \(2m-3\). The mixed sums cover the remaining \(2m^2\) residues in consecutive blocks, with the last block ending at zero modulo \(M\). Here \(K=m\), \(T=3m\), and \(2e=(T-K)^2\). Thus the coefficient two in this inequality is sharp. These examples have normalized cost tending to \(3/\sqrt2\). [Strict interval computation](Green33StrictInitialInterval.lean) · [Infinite equality family](Green33SharpRadixFamilies.lean)

## Scope and checks

The pinned Green 33 asks for ordinary bases with normalized size approaching \(\sqrt2\) at arbitrarily large orders. This result restricts the inputs of the weighted lifting theorem. Green's unrestricted existence question remains open. The OMA reduction gives an integer reformulation of its size hypothesis. [Pinned Green 33](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1589) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/3613) · [OMA reduction](https://github.com/lefttosolve2/open-math-agents/pull/116452) · [Left to Solve](https://lefttosolve.com/api/problems/Green33.green_33)

Integer enumeration checked the inequalities on all 981,484 valid certificates through order five with positive widths and radices at most three, and all 4,817,825 through order seven with widths and radices at most two. The ranges overlap. Another check verified the equality family for \(2\le m\le100\). Of the \(2^{18}\) splits of the published 18-label seed into disjoint long and unit labels, exactly 89 still cover all 130 residues by long strict sums and mixed sums.

The focused replay root is **Green33Order130RepairMinimum**. A fresh replay covers ten new modules and nineteen earlier dependencies with 117 named axiom reports. Ten additional reports accompany the host comparisons. The independent check compares the exact pinned ordinary-basis declaration and the previous weighted certificate type, including its cost and eligibility relation. Codex assisted with formalization and testing. [Replay instructions](../README.md#replay)
