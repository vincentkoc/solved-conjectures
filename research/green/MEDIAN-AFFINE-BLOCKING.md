# Largest affine subspaces in a median Hamming sumset

Choose \(K\) ordered bases independently and uniformly in \(\mathbb F_2^n\). In each basis take a closed Hamming ball of radius \(\lfloor n/2\rfloor\), with an arbitrary centre. Let \(A\) be the complement of their union, with an arbitrary further set \(T\) removed. Write \(D\) for the largest affine dimension in \(A+A\), using the same \(\mathrm{maxCosetDim}\) as Green 51. All the typical statements below hold simultaneously for every choice of centres and every \(T\) with \(2|T|<2^{\lfloor n/4\rfloor}\).

| Number of bases | Even dimension | Odd dimension |
| --- | --- | --- |
| \(K=1,2\) | \(D=n-2\) | \(D=n-1\) |
| \(K=5,6\) | \(D=n-3\) | \(D=n-1\) |
| Every fixed \(K\ge1\) | Bounds below | \(D=n-1\) |

For each fixed row of the table the fraction of exceptional basis tuples tends to zero as \(n\) grows. At five bases the quantitative estimate is \(2^{-\lfloor n/8\rfloor}+16^5(243/256)^n\). [Parity laws](median-affine-blocking/Green53MedianBlockingLaw.lean) · [Exceptional fraction](median-affine-blocking/Green53MedianBlockingRate.lean) · [Physical sumset](median-affine-blocking/Green53PhysicalCosetDimensions.lean)

For even \(n\), put \(\lambda_d=2^d(1-2^{-d})^K\). Whenever \(\lambda_d<1\) and \(K<2^s-1\), typical bases give \(d+1\le n-D\le s\). In particular, if \(2^j\le K<2^{j+1}\) and \(j\ge4\), the codimension is between \(j-\lfloor\log_2(j+1)\rfloor\) and \(j+2\). Here \(K\) is fixed before sending \(n\) to infinity. [Thresholds and dyadic bounds](median-affine-blocking/Green53AffineBlockingAsymptotic.lean)

## Proof

The exact cap count identifies the missing differences at the median. Odd dimension gives \(K\) points. In even dimension each basis contributes its antipodal word and its \(n\) neighbours at distance one. Whether an affine subspace avoids the sumset complement is therefore an affine blocking-set question. [Exact cap count](EXACT-ANTIPODAL-CAPS.md) · [Missing stars](median-affine-blocking/Green53MedianSyndromeStars.lean)

A set meeting every codimension-\(s\) flat in \(\mathbb F_2^n\) has at least \((2^s-1)(n-s+1)+1\) points. We formalize the classical bound by choosing a minimal blocking set, finding a flat with one point of intersection and counting its parallel fibres. Bishnoi, D’haeseleer, Gijswijt and Potukuchi give this inequality and its relation to the Jamison and Brouwer–Schrijver bound. Their random point construction also gives the first-moment exponent for blocking fixed-codimension flats. [Bishnoi et al., Eq. (1)](https://arxiv.org/html/2301.09457) · [Finite lower bound](median-affine-blocking/Green53BinaryBlockingLower.lean)

For a prescribed surjective map onto \(\mathbb F_2^d\), \(n\) independent uniform columns miss a specified value with probability \((1-2^{-d})^n\). Conditioning on invertibility costs at most a factor of four per basis. If some basis hits every value, any translate of its columns still meets every fibre of the map. Summing the failure bound over all linear maps gives the factor \(\lambda_d^n\). This applies to independent ordered bases and to the actual double \(A+A\). [Invertibility estimate](median-affine-blocking/Green53FrameSampleDensity.lean) · [Independent bases](median-affine-blocking/Green53TypicalStarBlockers.lean)

Finite enumeration checked the blocking lower bound for every codimension in dimensions one through four and counted the omitted column values over all 20,160 ordered bases in dimension four. The unrestricted Green 51 and Green 53 questions remain open. [Green’s problems](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf)

The independent qualification rebuilt 75 notebook sources and replayed 78 modules, including both pinned problem modules and their type comparison. All 243 distinct axiom reports used only the standard axioms. The 16 new notebook modules contain 60 checked declarations.

## Replay

Run from the pinned formal-conjectures checkout with the notebook path in NOTEBOOK.

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green53AffineBlockingAsymptotic
~~~
