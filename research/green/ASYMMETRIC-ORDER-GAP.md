# Exact reflection below an additive size gap

Let \(A+A=G\) in a finite abelian group of order \(q\), with \(k=|A|\). For every fixed \(\delta<(3+\sqrt{41})/16=0.58769\ldots\), all sufficiently large bases satisfying \(k-\sqrt{2q}\le\delta\) have a reflection \(c-A=A\). The cutoff in \(k\) is uniform in the group. Equivalently, every sequence of asymmetric full bases with \(k\to\infty\) satisfies
\[
       \liminf \frac{k^2-2q}{k}\ \ge\ \frac{3+\sqrt{41}}8 .
\]
Asymmetric means that no map \(x\mapsto c-x\) preserves the set. Summands may coincide. The sharpness of the constant remains open. [Order and size bounds](Green33AsymmetricOrderGap.lean)

## The finite inequalities

Write \(g=k^2-2q\), let \(D\) be the maximum nonzero ordered difference count, and choose a reflection center \(c\) with \(u\) unmatched labels. The polynomial reflection estimate gives \(u\le 3+5((g+k)/2+1)^{5/6}\) for a full basis. An asymmetric basis has \(1\le u\le k\). The following three inequalities hold at this center. [Polynomial reflection](POLYNOMIAL-REFLECTION.md) · [Finite certificate](Green33AsymmetricCertificate.lean)

| Estimate | Counting argument |
| --- | --- |
| \(D(D-2)\le 2(g+u+2)\) | Two distinct starts of a fixed nonzero difference give two unordered representations of the same sum. At the center each start has at most one such neighbor. [Local difference bound](Green33AsymmetricDifferenceCap.lean) |
| \(2ku\le g+(2D+5)u^2+2\) | Put \(C=A\cap(c-A)\). A hole \(z\) of \(C+C\) and its reflection \(2c-z\) must both be covered. Apart from sums of two unmatched labels and their reflections, each hole lies in an intersection of opposite translates of \(C\), of size at most \(D\). [Holes of the reflected core](Green33AsymmetricCoreHoles.lean) |
| \((u+D)(2k-u-3)\le(u+2D+1)(g+u+2)\) | Pairing labels at \(c\) gives \(r_A(c+t)\le d_A(t)+u\). The ordered sum and difference counts have equal first and second moments. Subtracting their contributions at \(c\) and zero compares \((r-1)(r-2)\) off center. The square of the discrepancy gives the displayed coefficient. [Fiber comparison](Green33AsymmetricFibers.lean) · [Off-center moments](Green33AsymmetricMoments.lean) |

Suppose \(g\le ak\) along growing asymmetric bases, with \(0\le a<2\). Then \(u/k,D/k\to0\), and the core inequality forces \(u\to\infty\). Set \(w=u/(u+D)\). The core and difference bounds give \(1\le(1+2a)w+o(1)\). The moment bound gives \(2+aw\le2a+o(1)\). Eliminating \(w\) yields \(4a^2-3a-2\ge0\), whose positive root gives the stated gap. [Finite elimination](Green33AsymmetricElimination.lean) · [Limits](Green33AsymmetricScales.lean)

## Relation to Green 33

Green asks for ordinary cyclic two-bases along unbounded orders with \(k/\sqrt q\to\sqrt2\). A fixed additive window is a stronger size hypothesis. The formal alternative says either symmetric witnesses approach that endpoint, or asymmetric witnesses do so with \(k-\sqrt{2q}>\delta\) for every fixed \(\delta<(3+\sqrt{41})/16\). These possibilities can coexist. A Lean type comparison matched the left side of **Green33AsymmetricGap.ordinary_iff** to the complete pinned **Green33.green_33** declaration. Existence remains open. [Cyclic alternatives](Green33AsymmetricAlternatives.lean) · [Pinned statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean#L43-L49)

Haanpää treats finite abelian sum covers and the unordered-pair count. Li and Chen use the ordered sum–difference energy identity. The notebook’s earlier results give an exact reflection at equality in \(2q\le k^2+2\) and an almost-invariant core in a growing window. The estimates above give exact invariance throughout the stated fixed window. [Haanpää, §2](https://cs.uwaterloo.ca/journals/JIS/VOL7/Haanpaa/haanpaa.pdf) · [Li and Chen, Lemma 2.1](https://doi.org/10.1017/S0004972717000302) · [Finite equality case](REFLECTION-RIGIDITY.md) · [Polynomial window](POLYNOMIAL-REFLECTION.md)

Enumeration through cyclic order 15 found 40,883 full bases and checked the finite difference, core and moment inequalities at 68,106 asymmetric maximizing centers with at least two representations. The independent Lean 4.33.1 replay of **Green33AsymmetricAlternatives** covers 22 notebook modules. The 25 new axiom reports use at most **propext**, **Classical.choice** and **Quot.sound**. Codex assisted with the formalization. [Replay instructions](../README.md#replay)
