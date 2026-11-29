# The sharp coefficient for lifts of the eighteen-label seed

Let \(S\) be the notebook's affine copy of the eighteen-label Lewis seed in \(\mathbb Z/130\mathbb Z\). For **every** positive cofactor \(n\), any ordinary two-basis \(A\) of \(\mathbb Z/(130n)\mathbb Z\) whose reduction modulo \(130\) is contained in \(S\) satisfies
\[
 |A|\ge18\sqrt n,\qquad |A|/\sqrt{130n}\ge18/\sqrt{130}.
\]
The fibers may have arbitrary sizes and shapes. Strict bases with the same quotient support attain this normalized coefficient in the limit along explicit square cofactors. Thus \(18/\sqrt{130}\) is the best asymptotic coefficient in this support class. The size budget and sumset for an unrestricted cyclic basis in Green 33 do not prescribe a quotient support. [Lower bound and limiting construction](Green33QuarticLiftRigidity.lean) · [Pinned Green 33](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean)

The seed is the affine copy of the degree-17 circulant in Lewis's Table 5. Lewis credits the diameter-two searches to Erskine and Lewis. The notebook previously gave strict upper constructions on all large multiples of 130. Here the upper and lower theorems explicitly require the same quotient support. [Lewis, Table 5](https://arxiv.org/pdf/1506.02844#page=14) · [Affine identification](QUARTIC-SEED.md) · [Cofactor constructions](ALL-SEED-MULTIPLES.md)

## A matching of unique ordinary sums

The nine pairs below partition the seed. Each of their nine different sums modulo 130 has only that unordered representation using \(S\), even when repetitions are allowed.

\[
 (0,2),\ (8,13),\ (14,32),\ (36,39),\ (56,65),\
 (74,91),\ (94,98),\ (116,117),\ (122,128).
\]

For a matched pair \((a,b)\), all \(n\) elements of the corresponding quotient row must come from \(A_a+A_b\). Hence \(|A_a||A_b|\ge n\), so \(|A_a|+|A_b|\ge2\sqrt n\). Summing the nine inequalities proves the bound. Equality forces every seed fiber to have size \(\sqrt n\). Quantitatively, throughout the class,
\[
 \sum_{s\in S} (|A_s|-\sqrt n)^2 \ \le\ |A|(|A|-18\sqrt n).
\]
Lean writes the left side as a sum over both endpoints of the nine pairs. [Finite certificate](Green33QuarticMatchingCertificate.lean) · [General matching bound](Green33ForcedPairMatching.lean) · [Stability](Green33MatchedFiberStability.lean)

## Missing sums and exceptional labels

For an arbitrary \(A\subseteq\mathbb Z/(130n)\mathbb Z\), let \(k=|A|\), \(e\) count its labels outside the prescribed quotient support, and \(h\) count the missing sums in the whole group. Then
\[
 18n\ \le\ \sqrt n(k-e)+2(h+ek).
\]
If \(5k\le81\sqrt n\), this implies \(9n\le157\sqrt n\,e+10h\). In particular \(e=o(\sqrt n)\) and \(h=o(n)\) cannot yield a limiting coefficient strictly below the seed benchmark. The finite estimate applies to approximate covers away from Green's limiting coefficient as well. [Robust certificate](Green33QuarticMatchingCertificate.lean) · [Fiber and discard counts](Green33ForcedLiftFibers.lean)

The argument works for any surjection of finite abelian groups with kernel order \(n\). First discard the \(e\) exceptional labels. At most \(ek\) additional sums can disappear. Each missing element belongs to a single quotient row. Endpoints from distinct matched pairs also use distinct fibers. These two disjointness properties allow the sum of the losses to be bounded by \(h+ek\) before applying the square-root estimate. [General finite result](Green33ForcedPairMatching.lean)

## Attainment

Set \(s=130!\) and \(Q=130st+1\). On \(\mathbb Z/(130Q^2)\mathbb Z\) the construction gives a strict basis confined to the seed, of cardinality between \(18Q\) and \(18(Q+s)\). In the CRT product, label \(a\) carries a progression with step \(s+aQ\). The notebook's progression-pair theorem fills the second coordinate for each pair of distinct seed labels. Reduction through CRT preserves the label. [Supported square lifts](Green33SupportedSquareLifts.lean) · [Progression-pair theorem](Green33StrictCoverLift.lean)

With the two-dimensional kernel \(\mathbb F_p^2\), equality holds exactly for every prime \(p\ge130\). Put the entire line of slope \(a\) in the fiber above seed label \(a\). Distinct lines sum to the plane, so the resulting \(18p\) labels form a strict basis in \(\mathbb Z/130\mathbb Z\times\mathbb F_p^2\). [Prime-plane construction](Green33DistinctSlopeFibers.lean)

The focused replay starts at **Green33QuarticLiftRigidity**. It includes 13 modules with 79 standard axiom reports, including 27 in the seven new modules. Codex assisted with the formalization and verification. [Replay](../README.md#replay)
