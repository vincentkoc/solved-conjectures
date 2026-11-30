# Logarithmic affine covering budgets

Let \(A\) be a uniformly chosen \(k=\lfloor\sqrt p\rfloor\)-subset of \(\mathbb Z/p\), for \(p\) prime. Let \(m(A)\) be the least number of affine images \(d_iA+b_i\), with \(d_i\ne0\), whose union \(T\) gives a full cover \(A+T=\mathbb Z/p\). The images may be chosen after observing \(A\). A nonempty sample always admits a cover. The formal definition assigns zero when there is no admissible cover. [Definition and monotonicity](Green39AffineCoverNumber.lean)

For every \(0<d<1/4\) and \(b>1\), with probability tending to one,
\[
  \lfloor d\log p\rfloor < m(A) \le \lceil b\log p\rceil.
\]
The upper bound can be achieved using only translates of \(-A\). Thus the number of images needed for full coverage has logarithmic order. The exact leading coefficient remains open. [Joint probability theorem](Green39LogAffineCover.lean)

## Lower bound

The counting argument gives a finite estimate for any finite abelian group of order \(N\ge k^2\). For \(c\ge1\), \(k\ge12(c+1)^2\), and a catalogue of \(L\) lists of \(c\) permutations each, the probability that one list leaves at most \(e^{-c-1}N/4\) targets uncovered is at most
\[
  L\exp\!\left(-\frac{e^{-2c-2}k}{32c^2}\right).
\]
Taking the loop-count cutoff \(4(c+1)\) in the extension count gives an expected uncovered fraction of at least \(3e^{-c-1}/4\). Exchanging one sample point changes the uncovered count by at most \(2ck\). Burntgogi's exchange concentration inequality and a union bound over the catalogue give the estimate. [Growing mean](Green39GrowingMean.lean) · [Finite catalogue bound](Green39GrowingCatalogue.lean) · [Concentration source](https://github.com/lefttosolve2/open-math-agents/pull/13768)

For cyclic order \(p\), the catalogue of all affine lists has size at most \(p^{2c}\). When \(c\le a\log k\) with \(a<1/2\), the exponential saving dominates this factor. In particular, for all sufficiently large \(k\), **every positive modulus** \(p\) with \(\lfloor\sqrt p\rfloor=k\) has full-cover probability at most \(1/k\) at budget \(\lfloor d\log p\rfloor\). For composite moduli, the slopes range over the units. [Entropy estimate](Green39AffineEntropy.lean) · [All-moduli lower tail](Green39SmallBudgetTail.lean)

## Upper bound and scope

If \(A-A\) leaves a fraction \(q\) uncovered, averaging shifts gives \(c\) translates of \(A-A\) leaving at most \(p q^c\) targets uncovered. For \(q<e^{-1/b}\) and \(c=\lceil b\log p\rceil\) this count is strictly less than one. At prime moduli the fixed-cardinality difference-set estimate puts \(q\) below \(e^{-1/b}\) with probability tending to one. Hemmady, Lott and Miller derived the corresponding critical difference-set density for independent inclusion in equation (2.11). [Reflected cover](Green39LogReflections.lean) · [Fixed-size result](ADAPTIVE-AFFINE-CENTRES.md) · [Hemmady–Lott–Miller](https://math.colgate.edu/~integers/r54/r54.pdf)

An affine list of length \(c\) gives at most \(ck\) translate centres. The proof checks its covering event against the unrestricted event in `Green39.proportionCoverable`, with the exact prime filter and sample size. Green 39 permits any \(100k\) centres. Its unrestricted limit remains open. [Pinned declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/39.lean) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1595) · [Bollobás–Janson–Riordan on unrestricted translate coverings](https://www2.math.uu.se/~svantejs/papers/sj240.pdf)

## Verification

The nine new modules passed independent kernel replay with Lean 4.33.1. The replay reused 23 dependency-closed kernel receipts from the fixed-budget proof. The new declarations produced 16 named axiom reports, the dependencies supplied 48 more, and seven further reports accompanied the direct source comparison. All used standard Lean axioms. Exact small cases checked the affine and reflected optima for 1,779 samples, including 1,453 applicable reflected-cover certificates. Thirty-six exact arithmetic checks exercised the finite threshold, including its equality case. Searches of DeepMind, Left to Solve and Open Math Agents found the fixed-budget result and Burntgogi's separate unrestricted one-percent result. Codex assisted with formalization and verification. [Fixed-budget proof](https://github.com/vincentkoc/solved-conjectures/pull/906) · [Replay](../README.md#replay)
