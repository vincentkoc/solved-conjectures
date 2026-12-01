# Small roots for sub-square-root omission sets

Let \(N=2^n\). Fix \(0<\varepsilon\le 1/2\). For every sufficiently large \(n\) and every \(D\subseteq\mathbb F_2^n\setminus\{0\}\) with \(d=|D|\le N^{1/2-\varepsilon}\), there is a set \(W\) of size \(O_\varepsilon(\sqrt N)\) with \(W+W=\mathbb F_2^n\setminus D\). Every such \(W\) has \(|W|^2\ge N-d\). The constant is uniform over all choices of \(D\) and both parities of \(n\). Alon proved that every prescribed complement with \(d=O(\sqrt{N/\log N})\) for a sufficiently small absolute constant is a sumset. Here the estimate controls the size of a root throughout every fixed power range below \(1/2\). [Cube theorem](repeated-axis-repairs/Green51SubsquareOmissionRoots.lean) · [Alon, §4](https://web.math.princeton.edu/~nalon/PDFS/sumset.pdf)

In a field plane of order \(q^2\), suppose that \(W\) avoids the forbidden sums, \(|W|\le 2iq\), and \(h\) permitted sums are missing. Adjoin a translated pair of lines after removing points that would introduce a forbidden sum. Averaging over slopes and translations gives a safe extension of size at most \(2(i+1)q\) with at most \(4(i+1)dh/q\) permitted sums still missing. After \(t\) steps there are at most \(q^2(4td/q)^t\) remaining. Once this bound is below one, the construction is exact. [Slope count](repeated-axis-repairs/Green51SlopeCollisionLists.lean) · [Contraction](repeated-axis-repairs/Green51SparseOmissionContraction.lean) · [Iteration](repeated-axis-repairs/Green51IteratedPlaneCertificates.lean)

In the cube put \(q=2^{\lceil n/2\rceil}\). For every integer \(k\ge1\), if \(d^k\le q^{k-1}\) and \(q>(24k)^{3k}\), then \(|W|\le6kq\). Projection from one extra binary coordinate handles odd dimension. Any initial \(A\) with \((A+A)\cap D=\varnothing\) admits an exact repair using at most \((d+1)6kq\) insertions and deletions in total. [Projection](repeated-axis-repairs/Green51EvenPlaneQuotients.lean) · [Power estimate](repeated-axis-repairs/Green51SubcriticalPowerBudgets.lean) · [Edit bound](repeated-axis-repairs/Green51SubsquareOmissionRoots.lean)

Independent enumeration over small field planes checked 131 contraction steps and 88,928 choices of slopes and translations. Among 48 forbidden sets tested, 42 reached exact coverage within six steps.

Independent qualification checked 32 notebook source hashes and 35 kernel objects. There were 1 prior dependency-closed receipts and 34 fresh checks, including both pinned host modules and the literal comparison. The 9 new modules matched independently compiled objects byte for byte. All 20 new declarations and 107 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51SubsquareOmissionRoots
~~~
