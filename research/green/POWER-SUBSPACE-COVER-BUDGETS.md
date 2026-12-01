# The cost of covering odd-degree fields with Frobenius-sheared cubics

Let \(K=\mathbf F_{2^m}\) with \(m\ge3\) odd. For a fixed \(e\ge0\), form graphs \(G_i\) of \(x\mapsto u_i x^3+b_i x^{2^e}+z_i\), with every \(u_i\ne0\). The coefficients may differ between graphs. The target is all \((h,y)\in K^2\) with \(h\ne0\).

Put \(H=\{h^{\,2^{e+m}-3}:h\in K^\times\}\). The least number of graph sumsets \(G_i+G_i\) covering the target equals one plus the least codimension of a binary subspace \(U\le K\) disjoint from \(H\). That codimension is the critical exponent of the binary matroid on \(H\), in the sense of Crapo and Rota. Every avoiding subspace gives a cover at its stated cost with all cubic coefficients equal to one. [Crapo and Rota, chapter 16](https://mitpress.mit.edu/9780262530163/on-the-foundations-of-combinatorial-theory/)

There is always a cover with \(m+1\) graphs. A cover with \(m\) graphs exists exactly when \(\gcd(2^{e+m}-3,2^m-1)>1\). In particular, the fourth-power shear \(e=2\) costs exactly \(m+1\). In every dimension \(m=117(6j+1)\), the fixed shear \(e=15\) needs at most \(2m/3+1\) graphs.

## From pairs of field elements to a subspace

Write \(A(s)_i=\operatorname{Tr}(b_i s/u_i)\) and \(B(t)_i=\operatorname{Tr}(t/u_i)\). The trace of one is one in odd dimension. On a nonzero row, the family misses a point precisely when \(A(h^{2^{e+m}-3})+B(t)=0\) for some \(t\). Thus \(U=A^{-1}(\operatorname{im} B)\) avoids the powers whenever the family covers. The vertical map \(B\) has positive rank, which gives \(\operatorname{codim}U\le k-1\) for \(k\) graphs. Conversely, choose coordinates for the quotient by \(U\). Nondegeneracy of the trace pairing realizes its coordinate functionals as \(\operatorname{Tr}(b_i s)\). Add one graph with \(b_i=0\) to impose the common vertical trace condition.

For a proper power subgroup \(H\), choose \(x\) outside it among the units. The one-dimensional binary space \(\{0,x\}\) is disjoint from \(H\). For the infinite sequence above, \(6553\) divides both \(2^{15}-3\) and \((2^m-1)/(2^{m/3}-1)\). All nonzero elements of the embedded subfield \(\mathbf F_{2^{m/3}}\) and all the relevant powers lie in the kernel of the \(x\mapsto x^{(2^m-1)/6553}\) map on units. A suitable scalar translates the subfield units into a disjoint multiplicative coset, giving an avoiding binary subspace of dimension \(m/3\). Subfields and their scalar multiples also appear in generalized Paley graph constructions. [Goryainov, Shalaginov and Yip](https://alco.centre-mersenne.org/articles/10.5802/alco.291/) · [Martin and Yip](https://arxiv.org/abs/2403.04312)

As an independent finite check, at \(m=11,e=8\) the orbit has 89 elements. Checking all 2,094,081 pairs of distinct nonzero linear forms against every possible third excluded three distinguishing forms. Four forms distinguished the orbit. Direct evaluation of the corresponding five graph sumsets covered all 4,192,256 nonvertical displacements. These exhaustive computations illustrate the theorem. The arbitrary-set question in Green 51 remains open.

Independent qualification checked 207 notebook source hashes and 210 kernel objects. There were 195 prior dependency-closed receipts and 15 fresh checks, including both pinned host modules and the literal comparison. The 12 new modules matched independently compiled objects byte for byte. All 31 new declarations and 707 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51FrobeniusCoverBudgetSpectrum
~~~
