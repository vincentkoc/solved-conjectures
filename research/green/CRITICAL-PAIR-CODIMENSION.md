# Positive frequency of exact codimension one radius above the median

Fix \(K\ge3\) and choose \(K\) independent uniform ordered bases of \(\mathbb F_2^n\). Along all sufficiently large odd dimensions, a fraction bounded below by a positive constant depending only on \(K\) has the following property. In each basis delete any closed Hamming ball of radius \((n+1)/2\), and then delete any set \(T\) with \(2|T|<2^{\lfloor n/4\rfloor}\). If \(A\) is what remains, **the largest affine flat in \(A+A\) has dimension exactly \(n-K\)**. Each successful tuple works for every choice of the centres and \(T\). The preceding two-value theorem confines the typical codimension to \(K\) and \(K+1\). The frequency of \(K+1\) and the existence of a limiting frequency at \(K\) remain open here. [Positive frequency and explicit lower bound](critical-pair-codimension/Green53CriticalPairCodimension.lean) · [Two-value theorem](THREE-ZERO-HAMMING-WINDOW.md)

## Quotient witnesses

Set \(M=2^K\). Split the ambient vector space into \(K\) coordinates and \(n-K\) coordinates. Each linear map \(f\) from the latter coordinates to the former supplies a surjection \(Q_f(x,y)=x+f(y)\). Choose half-size subsets \(S_i\) of the quotient and a common target \(w\). Each \(S_i\) contains zero, spans the quotient and has \(w\notin S_i+S_i\). Demand that all projected basis columns in chart \(i\) lie in \(S_i\) and that their sum vanish. Then the antipode and each of its shifts by at most two columns miss \(Q_f^{-1}(w)\) in every chart. The exact sumset criterion places this entire codimension-\(K\) fibre inside \(A+A\) outside an exceptional set of basis tuples of vanishing frequency. [Fibre inclusion](critical-pair-codimension/Green53CriticalRankGeometry.lean) · [Transfer to the original Hamming sets](critical-pair-codimension/Green53AttainedCriticalCodimension.lean)

For a uniform invertible basis the projected columns are uniform among spanning words. For each mask, prescribe a fixed generating prefix and reserve a suffix to correct the total sum using those generators and zero. The remaining columns are free in the mask. This gives a first-moment lower bound independent of \(n\) after summing over the \(M^{n-K}\) choices of \(f\). [Exact transport on spanning words](critical-pair-codimension/Green53UniformQuotientWords.lean) · [Spanning words with zero sum](critical-pair-codimension/Green53FullRankMaskWords.lean)

## Controlling pairs of witnesses

For two quotient maps use \(H=\operatorname{im}(f-g)\), with \(h=|H|\). In a single chart the unrestricted column probability is the average of \(|S_i\cap(S_i+u)|/M\) over \(u\in H\). Write \(P(H)\) for the product of these probabilities over the \(K\) charts. The masks satisfy \(MhP(H)\le 1\) for every \(H\), including \(H=0\) and the full quotient. For fixed \(f,H\), there are at most \(h^{n-K}\) maps \(g\) of this type. Conditioning the columns to form bases costs at most \(4^K\) in this upper bound. Thus the second moment is bounded by \(4^K\) times the number of quotient subspaces. Cauchy–Schwarz gives the positive lower frequency. [Column energy](critical-pair-codimension/Green53CriticalOverlapMass.lean) · [Second moment](critical-pair-codimension/Green53CriticalHalfMasks.lean) · [Finite lower frequency](critical-pair-codimension/Green53CriticalFrameFrequency.lean)

The masks are graphs of Boolean functions on \(K-1\) bits and the avoided element is the vertical unit. For odd \(K\), a nondegenerate quadratic bent function supplies every chart. For even \(K\), half the charts use each of two functions whose derivative counts add to the full population in every nonzero horizontal direction. The construction adds the term \(xy\) for each new coordinate pair. For a proper \(H\) this bounds \(P(H)\) by \(((1+1/h)/4)^K\). On the full quotient \(P(H)=4^{-K}\). The inequality \(h(1+1/h)^K\le2^K\) for \(1\le h\le2^{K-1}\) finishes the proper-subspace estimate. The Boolean ingredients belong to classical bent-function theory. The notebook proves the derivative counts and uses them in the random-basis sumset problem. [Rothaus, *On “bent” functions*](https://doi.org/10.1016/0097-3165(76)90024-8) · [Complementary functions](critical-pair-codimension/Green53PairedMaskExtension.lean) · [Product bound](critical-pair-codimension/Green53ProperMaskProducts.lean)

The two-flip obstruction uses the binary syndrome interpretation from covering-code theory. The statements concern complements of basis-dependent Hamming balls in the setting of Green 51 and 53. The unrestricted conjectures remain open. [Graham and Sloane, *On the Covering Radius of Codes*](https://mathweb.ucsd.edu/~ronspubs/85_01_covering_radius.pdf)

Independent qualification checked 128 notebook sources and 131 kernel objects. The 21 new modules, both pinned problem modules and a comparison with the literal definitions received fresh kernel checks. The remaining 107 objects matched earlier dependency-closed kernel receipts. All 435 distinct axiom reports used only the standard axioms, including all 69 declarations in the new modules.

## Replay

Run from the pinned formal-conjectures checkout with the notebook path in NOTEBOOK.

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green53CriticalPairCodimension
~~~
