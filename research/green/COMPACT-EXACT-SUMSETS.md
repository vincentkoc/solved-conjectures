# Small roots for prescribed omissions

Let \(N=2^n\), \(q=2^{\lceil n/2\rceil}\), and \(D\subseteq\mathbb F_2^n\setminus\{0\}\) have \(d\) points. If \(n\ge44\) and \(d^2\le q\), there is a set \(W\) whose double omits exactly \(D\) and whose size is at most \(3q+384d^2\le387q\). Every such root satisfies \(|W|^2\ge N-d\), so the construction has the optimal order \(\sqrt N\) throughout this range. Alon proved existence over a wider range of omissions, up to a constant times \(\sqrt{N/\log N}\). His probabilistic construction samples at density of order \(\sqrt{\log N/N}\). Here the bounds concern the size of a root and the number of edits needed to impose an exact complement. [Cube bound](compact-exact-sumsets/Green51CompactCubeWitnesses.lean) · [Order estimate](compact-exact-sumsets/Green51PrescribedDirectionEdits.lean) · [Alon, §4 and Theorem 2.1](https://web.math.princeton.edu/~nalon/PDFS/sumset.pdf)

In the field plane of order \(q^2\), choose three lines through the origin that avoid \(D\). Delete at most \(2d\) points from each line to prevent cross-line sums in \(D\). Any vector still missing must have exceptional coordinates in at least two of the three directions. Each exceptional list has at most \(4d\) values, leaving at most \(48d^2\) vectors to check. For each remaining permitted sum, two fresh points suffice whenever \(2d(3q+96d^2)<q^2\). This yields the sharper bound \(3q+96d^2\) directly in the plane. An additive equivalence transports it to an even-dimensional binary cube. One extra binary coordinate and projection give the odd-dimensional estimate. [Three-line estimate](compact-exact-sumsets/Green51ThreeAxisCover.lean) · [Pair completion](compact-exact-sumsets/Green51GreedyAllowedPairs.lean) · [Field-plane theorem](compact-exact-sumsets/Green51RegularSlopeSelection.lean)

For any initial \(A\) with \((A+A)\cap D=\varnothing\), put \(C=(A\setminus(D+W))\cup W\). Then \(C+C=D^c\), with at most \(d|W|\) points removed and at most \(|W|\) inserted. The finite edit theorem gives both bounds for each input. [Edit theorem](compact-exact-sumsets/Green51PrescribedDirectionEdits.lean)

An independent finite-field computation checked the three-line estimates for 208 choices of field, directions and forbidden sets. It checked exact sumset equality and the edit inequality in all 50 cases meeting the finite capacity bound, including 18 projected examples.

Independent qualification checked 22 notebook source hashes and 25 kernel objects. There were 0 prior dependency-closed receipts and 25 fresh checks, including both pinned host modules and the literal comparison. The 8 new modules matched independently compiled objects byte for byte. All 19 new declarations and 81 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51PrescribedDirectionEdits
~~~
