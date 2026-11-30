# Polynomial witnesses for all linear projections

Given any \(D\subseteq\mathbb F_2^n\), one can choose \(B\subseteq D\) satisfying \(f(B)=f(D)\) for every linear map \(f:\mathbb F_2^n\to\mathbb F_2^k\). Its size is at most \(H_k(D)\), the rank over \(\mathbb F_2\) of the evaluation matrix of all squarefree monomials of degree at most \(k\) on \(D\). In particular the subset preserves the occupancy of every affine fibre of every such map. The universal bound is \(H_k(D)\le\sum_{j=0}^k\binom nj\). [Simultaneous image equality](polynomial-kernel-witnesses/Green51EvaluationSpanRepresentatives.lean) · [Size bound](polynomial-kernel-witnesses/Green51DegreeBoundedProjectionBasis.lean)

For \(D=(A+A)^c\), let \(A\) have density at least \(1/2-c/\sqrt n\), with fixed \(0<c<1/\sqrt\pi\). For each fixed \(k\ge1\) there is a constant \(K>0\) such that, in every sufficiently large dimension, \(A+A\) contains the kernel of a linear map to \(k\) binary coordinates or \(H_k(D)\ge n^k/K^k\). Thus subquadratic evaluation rank at degree two suffices for codimension two, even when the cardinality bound alone does not apply. In the obstructed case the smallest subset preserving all these images has order \(n^k\), by applying the preceding cardinality theorem to the subset itself. [Rank alternative for sumsets](polynomial-kernel-witnesses/Green51FlatProjectionProfiles.lean) · [Cardinality theorem](SPARSE-FORBIDDEN-DIRECTIONS.md)

Write \(v_k(x)\) for the vector of monomial values at \(x\). For every \(f,y\), the indicator of \(f(x)=y\) is the polynomial \(\prod_{j<k}(1+y_j+f_j(x))\). Multilinear reduction on the binary cube makes this a linear form in \(v_k(x)\). Choose \(B\) so its columns span the columns on \(D\). An indicator vanishing on \(B\) vanishes throughout \(D\), which proves the simultaneous image equality. The evaluation rank is the usual affine Hilbert function on the Boolean cube. The new application uses a spanning subset as an input to the finite odd-girth obstruction. [Fibre polynomial](polynomial-kernel-witnesses/Green51LinearFibrePolynomials.lean) · [Finite rank bound](polynomial-kernel-witnesses/Green51HilbertRankObstructions.lean) · [Moran and Rashtchian, Definition 1](https://drops.dagstuhl.de/storage/00lipics/lipics-vol058-mfcs2016/LIPIcs.MFCS.2016.70/LIPIcs.MFCS.2016.70.pdf)

An independent binary-elimination calculation selected spanning columns for 1,680 finite cases and checked all 183,108 tested linear projection profiles. In 737 cases the selected set was strictly smaller than its input.

Independent qualification checked 71 notebook source hashes and 74 kernel objects. There were 65 prior dependency-closed receipts and 9 fresh checks, including both pinned host modules and the literal comparison. The 6 new modules matched independently compiled objects byte for byte. All 12 new declarations and 264 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51FlatProjectionProfiles
~~~
