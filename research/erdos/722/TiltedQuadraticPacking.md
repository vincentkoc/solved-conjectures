# Trading family size for overlap in quadratic Steiner systems

Let \(d\ge32\), \(q=4^d\), \(v=q^2+1\), and \(k=\lfloor\log_2 d\rfloor-4\). For **each** integer \(1\le a\le k\), there is a family \(\mathcal F_a\) on the same \(v\) points with all three properties below.

- Every member is an ordinary Steiner system \(S(3,5,v)\), with \(B=\binom v3/10\) blocks. The family contains at least \(2^{16ad(v-1)}\) distinct members.
- For all distinct \(H,K\in\mathcal F_a\) and every point permutation \(g\),
  \[
    |H\cap gK| < \frac{a}{k}\,\frac{4096d}{v-1}\,B .
  \]
- Some two distinct members of that same family satisfy
  \[
    |H\cap K|>\binom{q-2}{2}^{-1}\,B\ \ge\ \frac{2}{v-1}\,B
  \]
  in the identity labelling.

The pair witnessing the lower bound may depend on the family. Each pair satisfies the upper bound under every labelling. The underlying common system of carriers is essential to the lower-bound proof. The systems use precisely the pinned host predicate at strength three and block size five. Their orders form an infinite sequence inside the all-admissible-order statement. [Packing with a witness](Erdos722TunableSublinePacking.lean) · [Integer parameter](Erdos722LogarithmicMomentRank.lean) · [Pinned host](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/722.lean)

The earlier quadratic construction has cutoff \(\theta_d=4096d/(v-1)\) and guarantees \(2^{d(v-1)}\) members. At \(a=k\), the cutoff here is exactly \(\theta_d\), while the new family-size exponent is \(16k\) times the earlier one. At \(a=1\), the cutoff is \(\theta_d/k\), while the guaranteed exponent still increases sixteenfold. On the entire displayed sequence,
\[
  \lim_{d\to\infty}
  \frac{(v-1)\log\log(v-1)}{\log(v-1)}
      \frac{\theta_d}{k}=1024.
\]
All logarithms in this limit are natural. [Exact limiting constant](Erdos722IteratedLogOverlap.lean) · [Earlier quadratic packing](QuadraticMatchingOverlap.md)

For \(d=64\), one has \(v=2^{256}+1\) and \(k=2\). At \(a=1\) the cutoff is \(2^{-239}\) and there are at least \(2^{2^{266}}\) systems. At \(a=2\) the cutoff is \(2^{-238}\) and the count is at least \(2^{2^{267}}\).

## Tail estimate and packing

The field tower \(\mathbb F_4\subseteq\mathbb F_q\subseteq\mathbb F_{q^2}\) supplies the Witt designs on the carriers and on the whole point set. The refinements independently permute the local designs in different carriers. The earlier matching partition and conditional hit estimate bound the exponential moment for a fixed colour. Write \(D=\binom{\lfloor q/4\rfloor-3}{2}\), \(u=\lfloor q/8\rfloor\), and \(J=q(q^2+1)\). For each integer \(z\ge0\), Bernoulli's inequality gives
\[
  (1+z/D)^{uJ}\le (1+1/D)^{zuJ}\le 2^{64zq^2}.
\]
The packing argument pays for all \(v!\) point permutations and all matching colours. The same tail estimate applies to any carrier model with these parameters. [Tilted moment](Erdos722TiltedMatchingMoments.lean) · [Integral selection bound](Erdos722QuadraticTiltSelection.lean) · [Matching hits](Erdos722MatchingExposure.lean)

Use \(z=2^k-1\) and \(L=\lfloor32adq^2/k\rfloor\). A large overlap forces at least \(L\) hits in one colour, which contributes \((1+z)^L=2^{kL}\). Since \(16\cdot2^k\le d\), the moment cost is at most \(2^{4dq^2}\). The rounding of \(L\) costs fewer than \(k\) bits. After the permutation and colour costs, at least \(16adq^2\) bits remain in the size estimate. The more general packing theorem permits every integer \(k\ge1\) with \(16\cdot2^k\le d\) and every \(1\le a\le k\). [Overlap threshold](Erdos722TiltedSublineThreshold.lean) · [Tradeoff in a fixed model](Erdos722QuadraticSublineTradeoff.lean)

At the critical fraction \(1/\binom{q-2}{2}\), the earlier constant-weight packing inequality bounds a family supported on this carrier pool by \(2J\binom{q+1}{5}\) if every pair obeys the critical cutoff in the identity labelling. Even the smallest family-size guarantee above exceeds this bound. This forces a strictly larger intersection for one pair inside the constructed family. The upper and lower bounds still differ by a factor growing with \(d\) at \(a=1\). [Critical-pair witness](Erdos722QuadraticCriticalWitness.lean) · [Supported designs](Erdos722CarrierSupportedOverlap.lean)

## Attribution and verification

Witt's spherical geometries supply the designs, and the maximal-packing step follows the method of Gilbert. Keevash studies enumeration of designs with fixed parameters. Bollobás and Scott study maximal intersections under relabelling and the discrepancy of random hypergraphs. The bound here concerns a family of exact Steiner refinements with simultaneous all-permutation control. Historical priority for the quantitative tradeoff is unestablished. [Witt geometries](https://doi.org/10.1007/s10623-026-01888-w) · [Gilbert](https://doi.org/10.1002/j.1538-7305.1952.tb01393.x) · [Keevash](https://arxiv.org/abs/1504.02909) · [Bollobás and Scott](https://www.sciencedirect.com/science/article/pii/S0095895614000975) · [Random hypergraphs](https://people.maths.ox.ac.uk/scott/Papers/intrand.pdf)

On 29 November 2026, the DeepMind issue and PR search, Left to Solve index and Open Math Agents reductions were checked against the quantified tradeoff. The notebook's preceding fixed-threshold, cubic and quadratic bounds were compared directly. [Host PR](https://github.com/google-deepmind/formal-conjectures/pull/5495) · [Large Steiner systems](https://github.com/google-deepmind/formal-conjectures/pull/3524) · [Left to Solve](https://lefttosolve.com/api/solved) · [OMA reduction](https://github.com/lefttosolve2/open-math-agents/pull/17505) · [Previous quadratic bound](https://github.com/vincentkoc/solved-conjectures/pull/703)

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to the notebook checkout and run the following command.

```sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Erdos722IteratedLogOverlap
```

On Lean 4.33.1 the independent build compiled all 48 notebook dependencies and the kernel checker replayed them by exact module name. The eight new proof objects matched the development build byte for byte. A separate build replayed four pinned host modules. Twelve typed comparisons checked the host predicate, family size, block count, both overlap bounds, the limit and the two numerical endpoints at \(d=64\). All 19 new declarations and five imported comparison declarations passed the axiom audit against `propext`, `Classical.choice` and `Quot.sound`. The host’s open assertion has its existing `sorryAx`; none of the new declarations depends on it. Independent integer arithmetic also checked the tail estimates at nine exponents from 32 through 256.
