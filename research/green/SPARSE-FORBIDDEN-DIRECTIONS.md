# Sparse complements at the half-density threshold

Let \(A_n\subseteq\mathbb F_2^n\) have density at least \(1/2-c/\sqrt n\) for all large \(n\), where \(0<c<1/\sqrt\pi\). If \(|(A_n+A_n)^c|=o(n^2)\), then \(A_n+A_n\) eventually contains a subspace of codimension at most two. More generally, for each fixed positive integer \(k\), a complement of size \(o(n^k)\) guarantees a kernel of codimension at most \(k\) throughout the same range of \(c\). The uniform finite-dimensional alternative gives \(K=K(k,c)>0\) such that every sufficiently large instance contains the kernel or has at least \(n^k/K^k\) missing directions. [Sparse complement theorem](sparse-forbidden-directions/Green51SubquadraticSumsetComplement.lean)

There is a finite counting statement for arbitrary forbidden sets \(D\) of vectors in a binary space of dimension \(n\). Assume every odd zero-sum subset of \(D\) has cardinality at least \(g>0\), and every linear map to \(k\) binary coordinates vanishes on some vector of \(D\). For all nonnegative integers \(h,r\) such that \((h+1)(n+1+r)\le(2h+1)g\),
\[
  \binom{r}{k}\le |D|\binom{h}{k},
  \qquad (r+1-k)_+^k\le |D|h^k .
\]
The result applies to each subset of missing directions which already meets all the kernels. [Counting theorem](sparse-forbidden-directions/Green51ForbiddenDirectionCount.lean) · [Sumset specialization](sparse-forbidden-directions/Green51SparseComplementKernels.lean)

Use the presentation from a shortest odd circuit with \(m\ge g\) positions and \(z\le n+1-m\) additional basis labels. The forbidden vectors index rows on those positions, and every \(k\)-subset is contained in a row. Select a family \(X\) with occupied union \(U\) satisfying \((h+1)|X|\le |U|\), maximal subject to that growth condition. The parity-contraction estimate implies \(|U|\le |X|+z\). Every row then meets the remaining \(w=m-|U|\) positions in at most \(h\) points, so the elementary counting bound for a covering design gives \(\binom{w}{k}\le |D|\binom hk\). The union inequalities imply \((2h+1)m\le(h+1)(m+z+w)\), hence \(r\le w\). [Maximal rows](higher-circuit-covers/Green51SeededRowPacking.lean) · [Residual count](sparse-forbidden-directions/Green51ResidualSubsetCount.lean) · [Rank tradeoff](sparse-forbidden-directions/Green51SparseRowRank.lean)

For the density consequence choose \(h\ge k\) so large that \(2\pi c^2<(2h+1)/(h+2)\). The folded-cube density estimate gives a girth layer admitting \(r=\lfloor n/(h+1)\rfloor\). One may then take \(K=2h(h+1)\). Geelen and Nelson study odd circuits of fixed length in dense binary matroids. Here the odd-girth lower bound grows linearly in the rank and the lower bound on the number of directions is polynomial in that rank. An independent enumeration tested 98,706 set-and-codimension pairs through binary dimension four. Of these 33,003 met every kernel; they passed 297,430 finite bounds, including 2,266 with positive binomial lower bound. [Density scale](sparse-forbidden-directions/Green51SparseDensityScale.lean) · [Geelen and Nelson](https://www.math.uwaterloo.ca/~apnelson/oddcycles.pdf) · [Kohlmeyer and Kruer on Green 51](https://liamkruer.com/assets/work/conjectures/problems/green-51/paper/proof.pdf)

Independent qualification checked 65 notebook source hashes and 68 kernel objects. There were 52 prior dependency-closed receipts and 16 fresh checks, including both pinned host modules and the literal comparison. The 6 new modules matched independently compiled objects byte for byte. All 11 new declarations and 252 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51SubquadraticSumsetComplement
~~~
