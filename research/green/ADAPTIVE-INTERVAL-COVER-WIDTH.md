# Width of an adaptively chosen cyclic translate cover

Let \(A\) be a uniform \(k=\lfloor\sqrt p\rfloor\)-subset of the cyclic group of order \(p\). Both the translate set \(T\) and the origin of its containing interval may depend on \(A\). If \(m/k-\log k-\log\log k\to-\infty\), the probability that \(A+T\) covers with \(|T|\le Ck\) and \(T\) contained in a cyclic interval of length \(m\) tends to zero for each fixed positive integer \(C\). This holds along arbitrary growing positive cyclic orders. On the prime index and with \(C=100\), the pinned Green 39 limit is equivalent to the same limit after restricting to coverable samples for which *every* budget-feasible cover escapes every such interval. [Width limit](Green39IntervalReserveScale.lean) · [Prime-source equivalence](Green39AdaptiveIntervalWidth.lean) · [Pinned Green 39](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/39.lean).

For \(m/k-\log k\le c\) eventually, \(c\ge0\), put \(I(c)=(e^{-(c+1)}-e^{-(c+2)})/2\) and \(\delta(c)=I(c)/(4(1+I(c))\log2)>0\). The probability of *any* such cover of size at most \(\delta(c)k\log k\) tends to zero. At the corrected width \(m/k-\log k-\log\log k\to c\), the limsup with budget \(Ck\) is at most \(2^C\exp[-I(c)/2]\). The statements concern intervals in one prescribed cyclic coordinate. They give necessary width conditions. The unrestricted probability in Green 39 remains undetermined. [Positive fraction](Green39LocalWidthReadback.lean) · [Corrected window](Green39CorrectedWidthWindow.lean).

## Finite estimate

Partition the offset interval into \(N=\lfloor m/w\rfloor\) full blocks of \(w\) offsets. In a rooted spacing vector \(f\), a neighbouring pair with \(f_i\ge m-jw-1\) and \(f_{i+1}\ge jw+w-1\) forces every offset in block \(j\) to occur in every cover. For each offset there is an output with only one possible contributing centre in the whole interval. The disjoint matched pairs in the separated-hole estimate bound the probability that a prescribed family \(D\) of blocks all lack witnesses by \(e^{-\lambda |D|}\), where
\[
 \lambda=\lfloor k/2\rfloor\bigl(F(m+w-2)-F(m+2w-2)\bigr).
\]
Here \(F(v)\) is the uniform-composition tail for one gap in a rooted \(k\)-sample of order \(p\). With \(k\ge2\), \(k\le p\), \(0<w\), \(m<p\) and \(2(m+w-1)\le p-k\), the finite probability of a subcover of size at most \(Cw\) is at most
\[
 (1+x)^C\left(\frac{1+xe^{-\lambda}}{1+x}\right)^N \qquad (x\ge0).
\]
Expanding over all subsets of the missing witnesses gives this exponential-moment estimate under dependence. Rooting uses translation-invariance of the entire existence event, so no union over candidate subcovers is required. A shift of the allowed interval carries its cover back to an unshifted one by translating \(T\). [Forced blocks](Green39AdaptivePrivateBins.lean) · [Matched pairs](Green39QuotaBlockCertificates.lean) · [Moment estimate](Green39PrivateBinTail.lean) · [Rooting](Green39ContainedSampleRooting.lean) · [Finite probability](Green39PrivateBinBudget.lean) · [Translation](Green39LocalizedCoverTransport.lean).

The proof uses the exact uniform spacing distribution and negative dependence for disjoint blocks from the fixed-template packing criterion. The new existential quantifier allows all subcovers inside the interval to be selected after seeing the sample. The general translate-covering literature defines the minimum over the entire group and studies several size regimes. [Packing criterion](SEPARATED-HOLE-PACKING.md) · [Bollobás, Janson and Riordan](https://arxiv.org/abs/0910.3815).

Exact enumeration over 1,322 cyclic samples checked 15,992 forced-offset witnesses and 5,615 coverable instances. In the cyclic group of order 14, \(A=\{6,12,13\}\) requires every offset of the length-seven interval. A second enumeration covered 346,644 spacing profiles in 456 models, with 6,592 subset-avoidance checks and 4,668 weighted quota checks.

## Verification

Lean 4.33.1 compiled and independently kernel-replayed the 15 new modules and audited 53 named declarations. Dependency-closed receipts qualified 157 earlier notebook modules and 576 named reports. The exact generated host comparison agreed on 54 named checks in the development and independent environments. Its meta check compared the statement of Green 39 at the pinned prime filter, sample size, adaptive budget and limiting value. The input audit covered 282 pinned upstream sources and 1,405 object components. Each reported declaration used only axioms among `propext`, `Classical.choice` and `Quot.sound`.
