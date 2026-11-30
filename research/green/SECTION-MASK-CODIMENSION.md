# A wider radius window for random Hamming bases

Choose \(K\ge2\) independent uniform ordered bases of \(\mathbb F_2^n\). In each basis delete a closed Hamming ball of radius \(R\), with an arbitrary centre. Let \(A\) be the common complement after erasing a further set \(T\), and write \(s=2(R+1)-n\). If \(s\to\infty\) and \(C_K2^{(K-1)s}\le n\), the maximum dimension of an affine flat in \(A+A\) has codimension \((1+o(1))Ks\) in probability. The conclusion is simultaneous over the centres and all \(2|T|<2^{\lfloor n/4\rfloor}\). For two bases the new window allows \(s\) up to \(\log_2 n-O(1)\). The preceding estimate permitted \(\tfrac12\log_2 n-O(1)\). [Moving radii](section-mask-codimension/Green53WideRadiusFrequencies.lean) · [Previous window](GROWING-RADIUS-CODIMENSION.md)

The finite estimate holds simultaneously for every admitted radius with \(s\ge3\). With exceptional probability at most \(2^{-\lfloor n/8\rfloor}+(n+1)2^{-\lfloor n/2\rfloor}\) for all sufficiently large \(n\), the codimension lies between \(K(s-\lceil\log_2(s+1)\rceil)\) and \(Ks\). The constant \(C_K\) is explicit in the proof. [Simultaneous dimension bound](section-mask-codimension/Green53WideRadiusGeometry.lean) · [Explicit scale](section-mask-codimension/Green53LogarithmicMaskBudgets.lean)

## Counting obstructions

Project the coordinate columns of a basis to a \(d\)-dimensional quotient and adjoin zero. If sums of \(s-1\) labels miss a quotient point, some word of length \(s\) is shortest for its endpoint. Its columns are linearly independent. In their coordinates each section over the complementary \(d-s\) coordinates contains at most \(s+1\) labels. The section bound follows from Lev's diameter inequality by adjoining an extra binary coordinate. A padded list records each section, and \(d\) column images record the change of coordinates. This gives at most \(2^{d^2+s(s+1)2^{d-s}}\) candidate sets when \(s\le d\), each occupying at most a fraction \((s+1)/2^s\) of the quotient. If \(s>d\), a blocked alphabet is impossible. [Shortest-word coordinates](section-mask-codimension/Green53MinimalWordCoordinates.lean) · [Section bound](section-mask-codimension/Green53ThinSyndromeSections.lean) · [Encoding](section-mask-codimension/Green53SectionMaskCounts.lean) · [Lev, *Generating binary spaces*](https://www.sciencedirect.com/science/article/pii/S0097316503000189)

Taking a union over coded obstructions in each frame and over the quotient maps gives the stated probability bound. A separate finite enumeration checked 31,324 spanning alphabets containing zero in dimensions three and four, including 19,468 shortest words and 38,068 sections at the applicable lengths. Another 1,222 integer checks covered the entropy comparison. The Hamming-ball partition problem studied by Jaber and Kumar concerns different hypotheses. Green's unrestricted questions remain open. [Frame probability](section-mask-codimension/Green53InternalFrameMasks.lean) · [Joint probability](section-mask-codimension/Green53SectionWordProbability.lean) · [Jaber and Kumar](https://arxiv.org/abs/2606.07918)

Independent qualification checked 135 notebook source hashes and 138 kernel objects. It rebuilt or replayed 16 objects and verified 122 earlier receipts against their full dependencies. The 13 new notebook modules reproduced the development objects byte for byte. The checks covered 39 new named declarations, both pinned problem statements and 469 distinct standard-axiom reports.

## Replay

From the pinned formal-conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green53WideRadiusFrequencies
~~~
