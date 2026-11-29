# Finite patterns outside balls in aligned bases

Work in a reference coordinate system for \(\mathbb F_2^n\). Suppose that on one subspace of codimension \(d\), each of \(K\) linear coordinate systems agrees with a permutation of the reference coordinates. The coordinate systems, the \(K\) ball centres and the \(s\) points of a pattern are arbitrary subject to this agreement. Put \(m=Ks\).

* If \(2R+m+d<n\), at least \(2^n/[C_m(\lfloor\sqrt n\rfloor+1)^m]\) translations place the whole pattern outside every closed ball of radius \(R\). One may take \(C_m=4\cdot 2^{2^m}(4(m+1)+1)^m\).
* For every integer \(L\ge1\), if \(2R+m+d+\lfloor(\lfloor\sqrt n\rfloor+1)/L\rfloor<n\), the fraction of successful translations is at least \([4\cdot2^{2^m}(4(m+1)L+1)^m]^{-1}\), independently of \(n\).
* After \(t\) arbitrary additional erasures from the complement, subtract at most \(st\) from either lower count. A two-point pattern gives the estimate for every difference, so the double of the erased complement is the entire cube whenever the lower count stays positive.

Thus, with a fixed number of readings and a fixed codimension, any fixed positive multiple of \(\sqrt n\) of additional room below the equator gives a positive surviving fraction. The central-width result already gives an exponential count with a polynomial loss. [Finite bounds and erasures](aligned-basis-patterns/Green53AlignedWindowCounts.lean) · [Original coordinates and arbitrary reference chart](aligned-basis-patterns/Green53AlignedBasisCharts.lean)

## Why the square-root power appears

Encode the \(m\) desired distances by \(m\) sums of binary signs. Pair coordinates having the same column across all the readings. This leaves two copies of the same labelled index set and at most \(2^m\) extra coordinates. The existing sign-balancing theorem chooses signs on the extra coordinates so their discrepancy in each reading is at most \(m\). On the two copies, compare two independently chosen words, with the signs on the second word reversed. [Pairing](aligned-basis-patterns/Green53ColumnTwinIndices.lean) · [Sign balancing](Green53ThresholdRounding.lean)

For each row on \(h\) coordinates, the uniform signed sum has second moment exactly \(h\). At least half the words therefore have all \(m\) readings in a box of side \(O_m(\sqrt h+1)\). Cauchy–Schwarz counts ordered pairs in the same cell of any subdivision. Integer-width cells give the power \((\sqrt n+1)^m\). Cells of width proportional to \(\sqrt n\) give a constant loss. The unmatched coordinates cost only a factor depending on \(m\). [Variance](aligned-basis-patterns/Green53HammingDistanceVariance.lean) · [Quantized collisions](aligned-basis-patterns/Green53DistanceBinIndices.lean) · [Sharp central count](aligned-basis-patterns/Green53PairedColumnBalance.lean)

The exponent \(m/2\) is sharp for **simultaneous two-sided central slabs** of fixed width at least \(m\). For every \(m\ge1\), split the coordinates into \(m\) blocks of size \(2u^2\), and choose centres that negate successive initial blocks. Half the difference of consecutive readings recovers each block score, and half the sum of the first and last readings recovers the final score. The binomial upper bound in each independent block gives a fraction at most \((L+1)^m/u^m\) for slab tolerance \(L\). This sharpness statement concerns the two-sided tests. [Explicit examples](aligned-basis-patterns/Green53CentralSlabExamples.lean)

## Rank, centres and patterns

Each coset of the common agreement subspace has a set of at most \(d\) pivot coordinates. Balance the free coordinates first, then complete the word to the required syndrome. Each pivot costs at most one in signed discrepancy. The same lower fraction works on every parity fibre even when the centres depend on the syndrome. Every translated point of the prescribed pattern contributes one reading per ball. The direct column-multiplicity proof also gives the simpler finite bound \(2^n/(n+1)^{2^m}\) before erasures. [Pivot lemma](Green53ParityThresholds.lean) · [Fibre count](aligned-basis-patterns/Green53SyndromeInsertionBound.lean) · [Chart readings](aligned-basis-patterns/Green53CosetHammingReadings.lean) · [Direct multiplicity proof](aligned-basis-patterns/Green53BalancedColumnProducts.lean)

Jaber and Kumar study covering by balls in different bases. Their Theorem 1 treats two arbitrary bases, and Section 1.2 discusses discrepancy and varying numbers of bases. Here the bounds count entire prescribed patterns for bases with a common low-codimension agreement space. Green's general partition question remains open. [Jaber and Kumar](https://arxiv.org/html/2606.07918v1) · [Pinned declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/53.lean)

## Replay

From the pinned Formal Conjectures Lake checkout, run the notebook checker on the final module.

```sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green53CentralSlabExamples
```

Finite checks covered 528 column histograms, 1,568 syndrome fibres, 247 positive-radius pattern tests and 672 erasure tests. A separate enumeration checked 33,256 paired-word readings in 480 subdivided boxes and 74,954 block-score identities.
