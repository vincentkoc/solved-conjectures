# Minimum binary sumset roots with prescribed omissions

Let \(V=\mathbb F_2^n\), \(N=|V|\), and fix \(\varepsilon>0\). For every sufficiently large \(n\), every set \(D\subseteq V\setminus\{0\}\) with \(|D|\le N^{1/4-\varepsilon}\) admits an exact representation \(W+W=V\setminus D\). Write \(b_n(D)\) for the least possible \(|W|\). Uniformly in \(D\), the minimum has the same limiting coefficient as the ordinary binary two-basis minimum \(b_n(\varnothing)\).

- In even dimension, \(b_{2m}(D)/2^m\to c_{\rm even}\), where \(\sqrt2\le c_{\rm even}\le51/32\).
- In odd dimension, \(b_{2m+1}(D)/2^{m+1}\to1\).

The two assertions allow a different omission set in every dimension. The estimates for each parity use the same dimension threshold for all eligible sets. [Parity specialization](sparse-mask-basis-coefficients/Green51BinaryMaskParityLimits.lean) · [Uniform comparison](sparse-mask-basis-coefficients/Green51MaskSizeCoefficients.lean)

For the upper bound, fix a full two-basis \(B\) in a binary space of dimension \(b\). In \(b+2m\) dimensions, lift its labels to lines of different slopes in \(\mathbb F_{2^m}^2\), with two additional labels for diagonal sums. Deleting at most \(|D|(|B|+2)^2\) exceptional endpoints removes all forbidden sums. Each permitted sum lost in this step lies on one of at most \(|D|(|B|+2)^3\) affine lines. The small-root theorem supplies a repair inside the span of each line. Translating each repair preserves its own pair sums and avoids forbidden sums between different pieces. For large \(m\) the whole construction uses at most \((|B|+3)2^m\) points. [Pruning](sparse-mask-basis-coefficients/Green51MaskedSeedPruning.lean) · [Line repairs](sparse-mask-basis-coefficients/Green51OptimalSeedRepairs.lean) · [Size estimates](sparse-mask-basis-coefficients/Green51MaskedLiftScaleBudgets.lean)

For the lower bound, adjoining \(D\) and zero to any exact root gives a full basis of size at most \(b_n(D)+|D|+1\). Both additive errors disappear after normalization and passage to large seed dimensions. The even coefficient uses the binary basis limits and Wu’s radius-two construction. The odd coefficient uses Kohlmeyer and Kruer’s sparse covering-code construction, formalized by Faldor, and its propagation to every odd dimension. Alon proved existence for prescribed omissions at a larger scale. The present conclusion concerns the minimum number of summands. [Lower bound](sparse-mask-basis-coefficients/Green51SparseMaskSeedTransport.lean) · [Parity limits](MULTIPLE-BASES-IN-ABELIAN-POWERS.md) · [Odd basis minimum](ODD-BINARY-BASIS-OPTIMUM.md) · [Wu construction](https://github.com/vincentkoc/solved-conjectures/pull/869) · [Alon, §4](https://web.math.princeton.edu/~nalon/PDFS/sumset.pdf)

Finite checks over 112 field, label and omission configurations examined 826 forbidden ordered pairs and 52,020 missing permitted targets. Every missing target belonged to the indicated union of lines.

Independent qualification checked 60 notebook source hashes and 64 kernel objects. There were 0 prior dependency-closed receipts and 64 fresh checks, including the pinned Green 40, 51 and 53 modules and the literal comparison. The 10 new modules matched independently compiled objects byte for byte. All 23 new declarations and 203 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51BinaryMaskParityLimits
~~~
