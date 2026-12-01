# Cubic graph sumsets at bounded Frobenius degree

Let \(K\) be a field of order \(q=2^m\), with \(m\) odd. Choose \(k\ge1\) polynomials \(P_i\) supported on \(\{0,1,2,3\}\cup\{2^{j+2}:0\le j<d\}\). For the graphs \(G_i=\{(x,P_i(x)):x\in K\}\), count the vectors \((h,v)\) with \(h\ne0\) outside every \(G_i+G_i\). For fixed \(k,d\), the minimum count divided by \(q(q-1)\) tends to \(2^{-k}\) as \(m\) grows. The coefficients may vary with the field. Cubic polynomials attain the finite upper bound. Green 51's unrestricted question about affine subspaces in sumsets remains open. [Support and limiting count](bounded-frobenius-graph-sumsets/Green51BoundedFrobeniusSupport.lean) · [Cubic construction](bounded-frobenius-graph-sumsets/Green51FrobeniusGraphAttainment.lean)

For \(u\ne0\), differences on the graph of \(uX^3+L(X)+z\) along a nonzero row \(h\) are precisely the values \(v\) for which \(\mathrm{Tr}((v+L(h))/(u h^3))=1\). Here \(L\) is additive. A term \(c_j X^{2^{j+2}}\) therefore contributes \((c_j/u)h^{4\cdot 2^j-3}\) to the trace. The linear and quadratic terms contribute linear observations of \(h^{-1}\) over \(\mathbb F_2\). If a cubic coefficient vanishes, its graph covers a single value in each row. Discarding those values and the vertical row costs at most \((k+1)q\) pairs. [Normalized rows](bounded-frobenius-graph-sumsets/Green51FrobeniusNormalizedRows.lean) · [Finite counting loss](bounded-frobenius-graph-sumsets/Green51FrobeniusOmissionBudget.lean)

For \(T(x)=\sum_{j<d}c_jx^{4\cdot 2^j-3}\), write \(\mu=q^{-1}\sum_x(-1)^{\mathrm{Tr}(T(x))}\). Whenever \(\mu<0\), the elementary character estimate gives \(|\mu|^{2^d}\le4\cdot4^d/q\), uniformly in the coefficients. To see why differencing helps, write each power as a product of Frobenius maps indexed by its binary digits. In the full difference only bijective assignments of the digits to directions survive. Rotating powers inside the absolute trace yields a polynomial in the directions. A distinguished monomial from the largest exponent of maximal digit weight has a nonzero coefficient. A finite polynomial zero count now bounds the cube average. The classical Weil–Carlitz–Uchiyama theorem gives a stronger square-root estimate for individual nonconstant reduced polynomials. [Distinguished coefficient](bounded-frobenius-graph-sumsets/Green51PolarCoefficientPolynomial.lean) · [Negative character means](bounded-frobenius-graph-sumsets/Green51FrobeniusTowerCancellation.lean) · [Ben-Sasson and Gabizon, Theorem 3.1](https://theoryofcomputing.org/articles/v009a021/v009a021.pdf#page=9)

The reciprocal mixing estimate replaces \(h^{-1}\) in the linear observations by an independent variable at a cost tending to zero for fixed \(d,k\). In the resulting model, the trivial character contributes one. Each other character contributes zero or a shear mean bounded below by \(-o(1)\). Fourier inversion gives the lower bound \(2^{-k}-o(1)\) on the mass where all \(k\) traces vanish. [Observation model](bounded-frobenius-graph-sumsets/Green51FrobeniusModelDensity.lean) · [Omission lower bound](bounded-frobenius-graph-sumsets/Green51FrobeniusGraphDensity.lean)

Finite computations compared direct sums of graph points with the row criterion on 830,688 nonvertical vectors from 192 graphs over fields of orders 2, 8, 32 and 128, at depths zero through five. These included 123,552 tests with zero cubic coefficient. [Polynomial graph formulation](bounded-frobenius-graph-sumsets/Green51AdditiveCubicPolynomialGraphs.lean)

Independent qualification checked 162 notebook source hashes and 165 kernel objects. There were 129 prior dependency-closed receipts and 36 fresh checks, including both pinned host modules and the literal comparison. The 33 new modules matched independently compiled objects byte for byte. All 89 new declarations and 578 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51BoundedFrobeniusSupport
~~~
