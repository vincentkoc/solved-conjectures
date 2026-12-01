# Sparse octic graph sumsets over binary fields

Let \(K\) have \(q=2^m\) elements, with \(m\) odd. Choose \(k\ge1\) polynomials \(P_i\) over \(K\) supported on \(\{0,1,2,3,4,8\}\), and put \(G_i=\{(x,P_i(x)):x\in K\}\). Count the pairs \((h,v)\) with \(h\ne0\) outside every \(G_i+G_i\). Divide by \(q(q-1)\), the number of nonvertical vectors. As \(m\) tends to infinity through odd degrees, the minimum over the polynomial choices tends to \(2^{-k}\) for each fixed \(k\). The coefficients can depend on the field and can vanish. Cubics already attain the upper bound \(2^{-k}\). The general Green 51 question on affine subspaces in sumsets remains open. [Polynomial graph minimum](sparse-octic-graph-sumsets/Green51SparseOcticGraphSumsets.lean) · [Finite upper bound](sparse-octic-graph-sumsets/Green51OcticAttainedBound.lean)

Write \(P_i(x)=u_i x^3+e_i x^8+d_i x^4+b_i x^2+a_i x+z_i\). For \(u_i\ne0\), membership at \((h,v)\) is equivalent to an absolute trace being one. With \(t=v/h^3\), its argument is
\[
 t/u_i+(a_i/u_i)h^{-2}+(b_i/u_i)h^{-1}+(d_i/u_i)h+(e_i/u_i)h^5 .
\]
When \(u_i=0\), its graph self-sumset contains one value of \(v\) in each nonzero row \(h\). Removing these exceptional values loses at most \(kq\) pairs. The reciprocal trace estimates compare the proportion of simultaneous zeros with the model in which \(h^{-1}\) is replaced by an independent uniform field element. [Trace identity](sparse-octic-graph-sumsets/Green51OcticTraceReduction.lean) · [Independent model](sparse-octic-graph-sumsets/Green51JointTranslationLimit.lean) · [Row count](sparse-octic-graph-sumsets/Green51OcticOmissionBudget.lean)

A Fourier character of the independent model either vanishes on averaging over a linear variable or reduces to the mean of \((-1)^{\mathrm{Tr}(c h^5+d h)}\). For \(c\ne0\), squaring the character sum leaves at most sixteen nonzero contributions indexed by solutions of \(c^4h^{16}+ch=0\), each of absolute size at most \(q\), including the contribution at \(h=0\). This gives the lower bound \(-4/\sqrt q\) for each normalized character. The trivial character contributes one, so Fourier inversion gives at least \(2^{-k}-4/\sqrt q\) mass at zero in the model. Coulter gives exact evaluations for this class of character sums. The elementary estimate here suffices for the extremal graph count. [Coulter, *On the evaluation of a class of Weil sums in characteristic 2*](https://bpb-us-w2.wpmucdn.com/sites.udel.edu/dist/a/6463/files/2017/08/evensums-1dl4ldk.pdf) · [Elementary estimate](sparse-octic-graph-sumsets/Green51FifthPowerTraceBudget.lean) · [Fourier inversion](sparse-octic-graph-sumsets/Green51OcticModelDensity.lean)

Exact finite-field computations compared the row criterion on 155,754 coefficient and target choices in fields of orders 2, 8, 32 and 128. Another computation checked the quadratic character sums for all 86,870 coefficient pairs with \(c\ne0\) in the eight binary fields of sizes 2 through 256. [Polynomial support and actual self-sumsets](sparse-octic-graph-sumsets/Green51SparseOcticPolynomials.lean)

Independent qualification checked 131 notebook source hashes and 134 kernel objects. There were 0 prior dependency-closed receipts and 134 fresh checks, including both pinned host modules and the literal comparison. The 27 new modules matched independently compiled objects byte for byte. All 65 new declarations and 492 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51SparseOcticGraphSumsets
~~~
