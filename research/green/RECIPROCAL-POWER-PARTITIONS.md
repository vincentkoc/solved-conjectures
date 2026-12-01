# Reciprocal powers in binary partitions

Let \(K\) have order \(q=2^m\), let \(c\in K^\times\), and colour \(x\in K\) by \(\operatorname{Tr}_{K/\mathbf F_2}(c(x^{-1})^j)\), with \(j\ge1\) and \(0^{-1}=0\). Write \(A_0,A_1\) for the two classes. For every fixed \(j\), all sufficiently large \(m\) admit a single affine hyperplane contained in \(A_a+A_b\) for every \(a,b\in\mathbf F_2\). This gives the affine witness in Green 53 simultaneously for both self-sumsets and the mixed sumset of these partitions. The question for arbitrary partitions remains open.

## Boolean observations

Let \(r\) Boolean observations have degree at most \(d\) over \(\mathbf F_2\). A decoder can use any function of their joint value. Write \(\rho\) for its normalized sign correlation with the trace colour and put \(g=\gcd(j,q-1)\). The finite estimate is

\[
 |\rho|^{2^{d+1}}\le
 \frac{(2^r)^{2^d}\,g\bigl((2^{d+1}-1)(j+1)+2^{d+1}\bigr)}{q-1}.
\]

For fixed \(j,d\), every decoder has error fraction tending to \(1/2\) whenever \(m-2^d r\to\infty\). For fixed \(r,d\), the same conclusion holds with varying \(j=o(\sqrt q)\), or with \(j=o(q)\) and \(\gcd(j,q-1)=1\). These orders have explicit boundary examples. In a field of order \(2^{2t}\), the exponent \(2^t+1\) gives identically zero absolute trace when \(c=1\), because the image lies in the half-degree subfield. At \(j=q-2\) and \(q\ge4\), the exponent is coprime to \(q-1\) and the reciprocal power map is the identity. One linear observation then recovers the colour.

The uniform estimate follows by clearing the denominators of a sum of reciprocal monomials at distinct translates, bounding the number of zeros on additive cubes, and averaging nonnegative cube moments over multiplicative dilations. Each fibre of the power map has at most \(g\) points. Parseval on the observation cells bounds an arbitrary decoder by the Fourier coefficient of a linear combination of its observed bits. Carlet studied the high-order nonlinearity profile of the multiplicative inverse. Gao, Kan, Li, Xu and Wang give bounds for several other trace monomials. [Carlet](https://eprint.iacr.org/2006/459) · [Gao et al.](https://arxiv.org/abs/2309.11229)

## Sums of the colour classes

Put \(C(j,d)=j((2^{d+1}-1)(j+1)+2^{d+1})\). If \(16C(j,0)\le q-1\), at most \(8C(j,1)\) displacements are missing from any one or more of the four ordered colour-pair sumsets. The proof counts each type of pair exactly and bounds the second moment of the signed displacement sums. A set of at most \(m\) points in \(\mathbf F_2^m\) misses an affine hyperplane. Applying this to the union of the missing displacements gives the common witness as soon as \(m\ge8C(j,1)\).

The finite checks include 71,120 pole and zero-count evaluations, 90 power-fibre tests, 2,160 decoder tests of which 644 have a right-hand side below one, and 85,832 displacements across 130 partitions. The exact field calculations include square-order and coprime boundary examples. All counts use the original binary trace and both labels.

Independent qualification checked 111 notebook source hashes and 114 kernel objects. There were 0 prior dependency-closed receipts and 114 fresh checks, including both pinned host modules and the literal comparison. The 16 new modules matched independently compiled objects byte for byte. All 56 new declarations and 469 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green53PowerTracePartitionWitness
~~~
