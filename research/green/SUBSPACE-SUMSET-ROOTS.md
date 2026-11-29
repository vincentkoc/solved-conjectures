# Representing sets whose missing points lie in a subspace

Let \(V\) be an \(m\)-dimensional subspace of a finite binary vector space \(X\), with \(m\ge2\). Every set \(S\) satisfying \(0\in S\) and \(X\setminus S\subseteq V\) can be written as \(A+A=S\) if and only if
\[
\dim X\ \ge\ 2m+2.
\]
The quantifier over \(S\) allows an arbitrary pattern inside \(V\). In the first dimension below the threshold, \(X=\mathbb F_2^{2m+1}\), deleting just \(V\setminus\{0\}\) gives a nonsumset with \(2^m-1\) missing points. Alon's explicit example in the same odd dimension deletes \(2^{m+1}-1\) points. His general sufficient bound also covers missing sets that span the entire ambient space. [Intrinsic threshold and odd-dimensional example](fibres/Green51SubspaceSumsetThreshold.lean) · [Alon, *Large sets in finite fields are sumsets*, §4](https://web.math.princeton.edu/~nalon/PDFS/sumset.pdf)

## Constructing a root

Choose a complement \(W\) of \(V\) and write \(n=\dim W\). A graph \(\{(x,f(x))\}\) covers every sum outside \(V\) when every nonzero derivative \(x\mapsto f(x+a)+f(x)\) takes all values in \(V\). For \(n=m+2\), take \(K=\mathbb F_{2^m}\), choose \(b\in K\setminus\{0,1\}\), and use the four functions \(0,1/x,b/x,(1+b)/x\) on the four copies of \(K\), assigning value zero at \(x=0\). A shift between copies pairs the zero function with a permutation. Within copies, to produce \(v\ne0\) at shift \(a\ne0\), it suffices that \(\operatorname{Tr}(c/(av))=0\) for one of \(c=1,b,1+b\). The three binary traces sum to zero. The zero function supplies the value \(v=0\). For larger \(n\), keep the function on the zero slice of the new coordinates and set it to zero on every other slice. A shift between those slices sees every value of the original function. [Four functions](fibres/Green51InverseSlices.lean) · [Finite-field construction](fibres/Green51InverseCube.lean)

Write \(R=S\cap V\). To prescribe the sums in \(R\), replace each graph point \((x,f(x))\) by a fibre \(f(x)+B_x\) with \(0\in B_x\). This keeps the original graph. Its vertical sums are exactly \(\bigcup_x(B_x+B_x)\), since the two summands must lie in the same fibre and the translations cancel. The pairs \(\{0,r\}\) for \(r\in R\) suffice. Alon and Zamir use the corresponding two-fibre identity in their counting argument. [Fibre identity](fibres/Green51SumsetFibres.lean) · [Alon–Zamir, Lemma 23](https://doi.org/10.1137/24M165569X)

For the converse take \(R=\{0\}\) and \(n>0\). A root contains at most one point per fibre, so it extends to a graph. In any nonzero direction there are just \(2^{n-1}\) unordered pairs of domain points. At \(n=m+1\), surjectivity forces every derivative to take every value exactly twice. Nyberg's dimension bound for perfectly nonlinear binary maps would then require \(2m\le m+1\). The formal proof derives the bound by Walsh orthogonality and integer divisibility. At \(n=0\), a three-point nonsumset in the binary plane supplies a different obstruction. [Partial graphs](fibres/Green51PuncturedSubspace.lean) · [Walsh bound](fibres/Green51BalancedDimension.lean) · [Zero-dimensional complement](fibres/Green51SumsetPatternThreshold.lean) · [Nyberg, *Perfect nonlinear S-boxes*](https://doi.org/10.1007/3-540-46416-6_32)

## The largest root

For fixed \(R\) containing zero, let \(M\) be the largest size of a set \(B\) with \(0\in B\) and \(B+B\subseteq R\). Among families of such sets with \(\bigcup_B(B+B)=R\), let \(C\) be the minimum of \(\sum_B(M-|B|)\). Both quantities depend only on \(R\). Whenever \(m\ge2\) and \(n\ge m+2\),
\[
\max_{A+A=S}|A|=2^nM-C.
\]
A minimum-cost cover needs at most \(|R|\) different sets. Put them in separate fibres and fill every remaining fibre with a largest \(B\). Conversely, translate a representative of each nonempty fibre of any proposed root to zero. The resulting sets cover \(R\) and their total shortfall from \(M\) bounds \(C\) from above. [Minimum-cost cover](fibres/Green51VerticalCoverCosts.lean) · [Matching size bounds](fibres/Green51MaximumRoot.lean) · [Cube maximum](fibres/Green51CubeRootSize.lean)

When \(n>0\), the targets in this construction contain an affine hyperplane outside \(V\). Green 51's unrestricted guarantee for general sumsets remains open. [Pinned Green 51 declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/51.lean)

Run `lake env python3 "$NOTEBOOK/scripts/replay-research" Green51SubspaceSumsetThreshold Green51CubeRootSize` in the pinned Formal Conjectures Lake environment.
