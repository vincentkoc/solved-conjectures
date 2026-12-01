# Reciprocal-trace partitions of binary cubes

Identify the binary cube of dimension \(m\) with the additive group of the field \(K\) of order \(q=2^m\). Colour \(x\) by the absolute trace of \(1/x\), taking \(1/0=0\). For every \(m\ge4\) each colour class has \(q/2\) points and contains both summands of a representation of every vector. In Green 53 this gives the whole cube as an affine witness for either class. [Balanced cells and affine witnesses](reciprocal-trace-partitions/Green53PolynomialDecodingExample.lean) · [Coordinate-space partition](reciprocal-trace-partitions/Green53ReciprocalCubePartitions.lean)

Fix \(d,r\). In each dimension choose any \(r\) Boolean polynomial coordinates of additive degree at most \(d\) and any Boolean function of their joint value. The fraction of the cube on which that function disagrees with the trace colour tends to \(1/2\). Both the coordinates and the function may change with the dimension. Carlet's higher-order nonlinearity bound gives the fixed-degree distance asymptotic. The notebook obtains the decoder statement from finite character sums on the coordinate fibres. [Decoder error](https://eprint.iacr.org/2006/459) · [Fibre calculation](reciprocal-trace-partitions/Green51PolynomialFibreCancellation.lean)

For \(c,h\ne0\), let \(R_b(h)\) count \(x\) for which \(x\) and \(x+h\) both have reciprocal-trace colour \(b\) with multiplier \(c\). Write \(\chi(z)=(-1)^{\mathrm{Tr}(z)}\) and \(K(a)=\sum_{x\ne0}\chi(x+a/x)\). Then \(4R_b(h)=q+K(c/h)+2\chi(c/h)-1\) for either colour. The elementary fourth moment gives \(|K(a)|^4\le3q^3\); this suffices for strict positivity when \(q\ge16\). Charpin, Helleseth and Zinoviev studied the corresponding derivative weights. Direct enumeration also checks both representation counts for 86,368 ordered pairs of nonzero multipliers and shifts in fields of sizes 2 through 256 by powers of two. [Derivative weights](https://doi.org/10.1016/j.ffa.2005.08.007) · [Finite formula](reciprocal-trace-partitions/Green51ReciprocalColourRows.lean) · [Positivity](reciprocal-trace-partitions/Green51ReciprocalColourMultiplicity.lean)

For a fixed positive order \(s\), average the product of \(\chi(c/x)\) over the \(2^s\) vertices of an additive cube, allowing all base points and direction tuples. The average multiplied by \(q\) tends to \(2^s-2\) as the field order grows, uniformly for nonzero multipliers. The proof counts dependent directions and bounds the contribution of independent directions whose reciprocal sum vanishes. Repeated Cauchy–Schwarz then bounds correlations with bounded-degree Boolean polynomials. [Character moment](reciprocal-trace-partitions/Green51TraceCubeProducts.lean) · [Phase bound](reciprocal-trace-partitions/Green51UniformCubeCorrelation.lean)

Carlet and Hou treat reciprocal sums on affine spaces. Tang, Mandal and Maitra compute low-order inverse-function moments. Cheng gives stronger zero-sum subspace counts in part of the growing-dimensional range. [Carlet and Hou](https://arxiv.org/abs/2407.14660) · [Tang, Mandal and Maitra](https://eprint.iacr.org/2020/920) · [Cheng](https://arxiv.org/abs/2610.06445)

Independent qualification checked 94 notebook source hashes and 97 kernel objects. There were 66 prior dependency-closed receipts and 31 fresh checks, including both pinned host modules and the literal comparison. The 28 new modules matched independently compiled objects byte for byte. All 82 new declarations and 405 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green53PolynomialDecodingExample
~~~
