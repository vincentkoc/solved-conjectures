# Minimum omissions for Frobenius graphs

Let \(K=\mathbf F_{2^m}\), with \(m\ge3\) odd. Fix an exponent \(e\ge0\). For each of \(k+1\) polynomials \(u_i x^3+b_i x^{2^e}+z_i\), take the sumset of its graph with itself. Each \(u_i\) must be nonzero. Count the nonvertical points \((h,y)\), \(h\ne0\), that belong to none of these sumsets.

Put \(j=2^{e+m}-3\), \(d=\gcd(j,2^m-1)\), and \(H=\{h^j:h\in K^\times\}\). The smallest possible count is
\[
  2^{m-1} d \min_{\substack{U\le_{\mathbf F_2}K\\\operatorname{codim} U\le k}} |H\cap U|.
\]
Some minimizing family always has every \(u_i=1\) and every \(z_i=0\). If the minimum is positive, every minimizing family has all its \(u_i\) equal. For \(d=1\) the count simplifies to \(2^{m-1}(2^{m-k}-1)\) when \(k\le m\), and to zero when \(k\ge m\). [Exact minimum and coefficient rigidity](power-orbit-omission-extrema/Green51FrobeniusOmissionRigidity.lean) · [Permutation formula](power-orbit-omission-extrema/Green51PermutationOmissionMinimum.lean)

For an arbitrary family, write \(B(t)_i=\mathrm{Tr}(t/u_i)\), \(A(s)_i=\mathrm{Tr}(b_i s/u_i)\), \(r=\operatorname{rank}B\), and \(U=A^{-1}(\operatorname{im}B)\). Each \(h\ne0\) such that \(h^j\in U\) contributes \(2^{m-r}\) missed points. Every element of \(H\) occurs for exactly \(d\) values of \(h\). Also \(r\ge1\) and \(r+\operatorname{codim}U\le k+1\). [Fibre count](power-orbit-omission-extrema/Green51OddCubicOmissionWeights.lean) · [Multiplicative orbit sections](power-orbit-omission-extrema/Green51BinaryPowerOrbitSections.lean)

If the section is nonempty, a binary hyperplane of \(U\) retains strictly less than half its weight. Indeed, summing the character sums over all linear functionals gives zero because the section omits the origin. The zero functional contributes a positive sum, so some other functional has negative sum. Repeating this cut at most \(r-1\) times gives a subspace of codimension at most \(k\). The trace pairing realizes that subspace with all \(u_i=1\). When \(r>1\) and the original family missed a point, the first cut already gives a strict improvement after accounting for the new vertical fibre size. At zero omissions the formula specializes to the critical-exponent cover criterion. [Strict hyperplane cut](power-orbit-omission-extrema/Green51StrictPowerOrbitCut.lean) · [Cover criterion and references](POWER-SUBSPACE-COVER-BUDGETS.md)

Finite checks used two field sizes. In \(\mathbf F_8\), direct graph addition gave minima \(28,12,4,0\) at family sizes one through four for each of the three Frobenius exponents modulo three. In \(\mathbf F_{2048}\) at \(e=8\), the power subgroup has order 89 and index 23. The least section sizes for \(k=0,1,2,3,4\) were \(89,33,9,1,0\), giving \(2{,}096{,}128,\ 777{,}216,\ 211{,}968,\ 23{,}552,\ 0\) missed points. For \(k=3\), the enumeration used 23 multiplicative coset representatives for the first trace coefficient and all 48,163,863 resulting choices of two more distinct nonzero coefficients. Four explicit trace coefficients gave an empty section. These figures are computational checks. The arbitrary-set question in Green 51 remains open.

Independent qualification checked 220 notebook source hashes and 223 kernel objects. There were 207 prior dependency-closed receipts and 16 fresh checks, including both pinned host modules and the literal comparison. The 11 new modules matched independently compiled objects byte for byte. All 36 new declarations and 747 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51PermutationOmissionMinimum
~~~
