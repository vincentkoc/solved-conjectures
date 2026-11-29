# Median erasure budget on a common linear hyperplane

Let \(A\subseteq\mathbb F_2^n\) contain at least half of the \(N=2^n\) points. Split it uniformly into \(L\) labelled parts of balanced sizes. The first \(|A|\bmod L\) labels receive the ceiling size. For each colouring, ask for one linear hyperplane contained in every part's sumset after every deletion of at most \(t\) points from that part. The hyperplane can depend on the colouring and must work for all deletions. In the range below, let \(J_{n,L}\) be the largest \(t\) for which at least half the colourings succeed for **every** such \(A\). [Exact maximum](median-hyperplane-erasures/Green51GreatestMedianErasure.lean.in)

For every sequence \(L=L_n\ge2\) with \(2L^2(n+1)^5\le 2^n\) eventually,
\[
 J_{n,L}\sim\frac{2^n}{4nL^2}.
\]
This includes fixed \(L\ge2\) and every sequence with \(L_n\ge2\) eventually and \(\log_2 L_n/n\to\beta<1/2\). Put
\[
 D_{n,L}=n-\frac{2^n}{4L^2J_{n,L}}.
\]
The subsequential limits of \(D_{n,L}/\lfloor\log_2n\rfloor\) fill \([1,2]\). Its mean absolute distance from two tends to zero, and the dimensions where that distance exceeds any fixed positive tolerance have natural density zero. [Leading term](median-hyperplane-erasures/Green51MedianHyperplaneGrowth.lean.in) · [Cluster set](median-hyperplane-erasures/Green51MedianHyperplaneSpectrum.lean.in) · [Typical dimensions](median-hyperplane-erasures/Green51TypicalMedianHyperplane.lean.in) · [Colour growth](median-hyperplane-erasures/Green51SubcriticalColourSchedules.lean)

The estimate comes from comparing the coloured problem with the uncoloured popularity \(G_n\), the largest guaranteed minimum ordered representation count on a linear hyperplane. For every \(n\ge40\) and \(L\ge2\) meeting the displayed size bound,
\[
 |2L^2J_{n,L}-G_n|\le\frac{17\,2^n}{(n+1)^2}.
\]
For \(n\ge68\) the effective denominator correction \(D_{n,L}\) differs from \(n-2^n/(2G_n)\) by at most 68. This transfers the exceptional subsequences as well as the typical limit. [Finite comparison](median-hyperplane-erasures/Green51MedianErasureComparison.lean.in) · [Uncoloured spectrum](HYPERPLANE-CORRECTION-SPECTRUM.md) · [Uncoloured mean](TYPICAL-HYPERPLANE-CORRECTION.md)

For each nonzero direction \(z\), the unordered pairs \(\{x,x+z\}\) are disjoint. A fixed part in a uniformly balanced colouring is a uniform subset of its prescribed size. A two-sided exponential-moment estimate for these pairs, conditioned on that size, controls the ordered counts \(r_C(z)\) simultaneously for every part \(C\) and every nonzero \(z\). Outside a fraction at most \(e^{-n}\), each \(L^2r_C(z)\) differs from \(r_A(z)\) by less than \(3L+16\,2^n/(n+1)^2\). Keeping \(z\) after every \(t\)-point deletion is equivalent to having more than \(t\) unordered pairs. The upper median comparison uses an input that fails the next integer level of uncoloured popularity. [Direction estimates](median-hyperplane-erasures/Green51AllPartitionDirections.lean) · [Uniform balanced words](median-hyperplane-erasures/Green51BalancedWordConcentration.lean.in) · [Deletion criterion](median-hyperplane-erasures/Green51PartitionErasureMargins.lean)

Random splitting of additive bases goes back to Erdős and Nathanson. Fixed-size random Cayley digraph diameter estimates and the independent-generator diameter thresholds concern a single random generating set. The comparison here takes a worst case over half-dense inputs and a median over balanced splits of each input. [Erdős–Nathanson](https://old.renyi.hu/~p_erdos/1988-25.pdf) · [Lladser–Potočnik–Širáň–Wilson](https://dmtcs.episciences.org/articles/588) · [Christofides–Markström](https://arxiv.org/abs/1108.3547) · [Green's original question](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/51.lean)

## Replay

Use the [affine multiplicity replay instructions](AFFINE-SUM-MULTIPLICITY.md#replay) for the pinned Formal Conjectures environment and TCSlib checkout.

```sh
work=$(mktemp -d)
lake env python3 "$NOTEBOOK/research/green/affine-sum-multiplicity/replay-affine-multiplicity" \
  "$TCS" "$work/bonami" --notebook "$NOTEBOOK" \
  --modules Green51MedianHyperplaneSpectrum Green51TypicalMedianHyperplane Green51GreatestMedianErasure Green51SubcriticalColourSchedules
```
