# How many labels does it take to plant an affine flat in a sumset?

Choose \(A\) uniformly among the \(2^{\lceil n/2\rceil}\)-element subsets of \(\mathbb F_2^n\). Write \(L=\lfloor\log_2 n\rfloor\) and \(k=L+\lfloor\log_2(L+1)\rfloor+17\). Let \(m(A)\) be the least number of labels one can add to \(A\) to make its sumset contain an affine flat of dimension at least \(k\). For \(n\ge 2^{40}\), outside a fraction at most \(2^{-n-\lfloor n/2\rfloor}\) of samples,
\[
  64n(L+1) < m(A)^2 \le 1179648n(L+1).
\]
The additions and the flat can both depend on the entire sample. In particular the required number of insertions has order \(\sqrt{n\log n}\). [Finite probability bound](planted-sumset-flats/Green51AdversarialFlatPlanting.lean) · [Bounds on the minimum](planted-sumset-flats/Green51PlantingSqrtScale.lean)

The lower bound holds simultaneously for every flat of dimension at least \(k\). Adding at most \(\lfloor 2^{\lfloor k/2\rfloor}/16\rfloor\) labels fails to cover even one of them outside the stated exceptional set. For the upper bound, name any one affine \(k\)-flat in advance or select it after observing the sample. Write its direction as the direct sum of subspaces of dimensions \(\lfloor k/2\rfloor\) and \(\lceil k/2\rceil\). Translating one subspace by a point of the flat makes their sum the entire target. Their union uses at most \(2^{\lfloor k/2\rfloor}+2^{\lceil k/2\rceil}\) labels. This construction works for every starting set. [Prescribed targets](planted-sumset-flats/Green51PlantAnyAffineFlat.lean)

To prove the lower bound, fix a candidate flat and partition the cube into cosets of its linear span. Both summands of a representation of a target point lie in one coset. If the original occupancy of each coset is at most \(r\), adding \(u\) labels produces at most \(u(r+u)\) new sums within cosets. The bound includes pairs formed entirely from new labels. It holds for all choices of the added labels at once. A separate estimate handles high occupancies and cells that contained at least three original points. [Effect of additions](planted-sumset-flats/Green51AdversarialCellSums.lean) · [Occupancy bounds](planted-sumset-flats/Green51RobustOccupancyFraction.lean)

The remaining cosets each supply at most one nonzero target sum. For a set of \(b\) target sums, write \(X\) for the number supplied in this way. Summing the probabilities of observing all members of each subset bounds the exponential moment \(\mathbb E\,2^X\) by \((31/16)^b\) in the independent-cell model used in the proof. The probability of missing at most \(\ell\) target sums is thus at most \(2^\ell(31/32)^b\). This pays for all possible target flats and for conditioning the sample on its exact size. The preceding uniform-slice theorem estimated the largest dimension before insertions. [Partial coupon coverage](planted-sumset-flats/Green51MarkedCouponDeletions.lean) · [Union over flats](planted-sumset-flats/Green51VulnerableRootSets.lean) · [Uniform-slice theorem](UNIFORM-SLICE-AFFINE-FLATS.md)

As a finite illustration of the minimum, one insertion suffices and is necessary to cover all of \(\mathbb F_2^3\) from each of its 70 four-element samples. For the whole four-dimensional cube, 1,680 of the 1,820 four-element samples need two insertions and 140 need three. These counts enumerate the whole-cube targets directly.

Independent qualification checked 330 notebook source hashes and 333 kernel objects. There were 318 prior dependency-closed receipts and 15 fresh checks, including both pinned host modules and the literal comparison. The 12 new modules matched independently compiled objects byte for byte. All 43 new declarations and 1179 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51PlantingSqrtScale
~~~
