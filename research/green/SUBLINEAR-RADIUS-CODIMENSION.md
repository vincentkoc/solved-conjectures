# Hamming sumset codimension for sublinear radius excess

Choose \(K\ge1\) independent uniform ordered bases of \(\mathbb F_2^n\). Delete one closed Hamming ball of radius \(R\) in each basis, centred arbitrarily, and a further set \(T\) with \(2|T|<2^{\lfloor n/4\rfloor}\). Let \(A\) be the survivors and \(s=2(R+1)-n\). Whenever \(s\to\infty\) and \(s=o(n)\), the codimension of a largest affine flat in \(A+A\), divided by \(Ks\), tends to one in probability. Each good tuple works for every choice of centres and erasures. This includes \(s\) of order \(\sqrt n\) and \(n/\log n\). [Sublinear radius law](sublinear-radius-codimension/Green53SublinearRadiusLaw.lean)

A finite estimate gives the order of quantifiers explicitly. For every integer \(h\ge16\) there is an explicit \(C_{K,h}\) such that, for all sufficiently large \(n\), the same tuple works throughout \((h+1)^2\le s\le n/C_{K,h}\), with exceptional probability at most \(2^{-\lfloor n/8\rfloor}+(n+1)2^{-n}\). The codimension is between \(K(s-7(\lfloor s/h\rfloor+1))\) and \(Ks\). The preceding logarithmic-radius result has a smaller additive error in its window. [Linear window](sublinear-radius-codimension/Green53LinearWindowCodimension.lean) · [Explicit constants](sublinear-radius-codimension/Green53RelationBlockSizes.lean) · [Logarithmic window](SECTION-MASK-CODIMENSION.md)

## Short dependencies among the columns

If the projected columns in a \(d\)-dimensional quotient miss a word at length \(s-1\), choose a shortest word of length \(s\). Use its independent columns as the first \(s\) directions. Any sum of at most \(2t\) projected columns that vanishes on the last \(d-s\) coordinates must have Hamming weight at most \(2t\) on the first \(s\). A heavier sum would replace part of the shortest word by fewer labels. [Norm bound](sublinear-radius-codimension/Green53SyndromeWeightContraction.lean)

On the last coordinates, choose a maximal index set \(J\) with no nonempty zero sum of at most \(2t\) columns. Distinct \(t\)-subsets of \(J\) have distinct sums. This is the Hamming sphere-packing argument, giving \(\binom{|J|}{t}\le2^{d-s}\). Every column outside \(J\) participates in a short relation with columns in \(J\). Once the last coordinates and the labels on \(J\) are fixed, the first \(s\) coordinates of each remaining column must lie in a prescribed radius-\(2t\) ball. Conditioning independent uniform columns on being a basis costs at most a factor of four per frame. Taking \(t=\lfloor s/(h+1)^2\rfloor+1\) makes \(|J|=O_{K,h}(s)\). This is what admits sublinear \(s\). [Packing bound](sublinear-radius-codimension/Green53TailPackingBounds.lean) · [Conditional count](sublinear-radius-codimension/Green53TailConstrainedArrays.lean) · [Frame restriction](sublinear-radius-codimension/Green53QuotientRelationCoordinates.lean) · [Hamming, 1950](https://doi.org/10.1002/j.1538-7305.1950.tb00463.x)

An independent finite enumeration checked 360,448 assignments of first coordinates across 88 tail arrays. The translated-coordinate count agreed exactly with the product of ball sizes in every case. The proof uses random bases; the unrestricted questions posed by Green remain open. [Green, Problems 51 and 53](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf) · [Jaber and Kumar on covering with Hamming balls](https://arxiv.org/abs/2606.07918)

Independent qualification checked 151 notebook source hashes and 154 kernel objects. Of these, 135 had matching recursive receipts and 19 were checked afresh, including both pinned Green modules and the literal comparison fixture. The 16 new notebook objects matched an independent build byte for byte. All 47 new declarations and 516 distinct reports across the proof used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green53SublinearRadiusLaw
~~~
