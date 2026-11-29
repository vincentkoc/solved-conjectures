# Popular sums after nonsymmetric edits

For \(A\subseteq\mathbb F_2^n\), write \(r_A(z)=|\{x\in A:z+x\in A\}|\). Put
\[
w_n=\left\lceil 2\sqrt{n\log(n+1)}\right\rceil,\qquad
J_n=\left\lfloor \frac{2^{\,\max(n-w_n,0)}}{4(n+1)^2}\right\rfloor .
\]
Consider every \(A\) obtained by at most \(J_n\) deletions and at most \(J_n\) insertions from a coordinate-permutation-invariant set. The edits may be chosen arbitrarily. For each \(C>0\), the least integer \(b\) guaranteeing an affine flat of codimension at most \(b\) in \(\{z:r_A(z)>J_n\}\) for all large \(n\) and all such \(A\) of density greater than \(1/2-C/\sqrt n\) is
\[
\lfloor C\sqrt{2\pi}\rfloor+1.
\]
Moreover, \(\log(J_n+1)/n\to\log2\). Both the edit budget and the required number of ordered representations are exponential at this rate. [Optimal codimension](popular-sum-perturbations/Green51SharpPopularCodimension.lean) · [Growth of the threshold](popular-sum-perturbations/Green51PopularThresholdGrowth.lean)

For a symmetric reference set \(D\), keep the points whose Hamming weights \(i\) satisfy \(|2i-n|\le w\), obtaining \(D_w\). Every \(z\in D_w+D_w\) has
\[
  (n+1)^2\bigl(r_A(z)+2|D\setminus A|\bigr)\ge 2^{\max(n-w,0)} .
\]
To count witnesses, write \(d=|z|\) and choose the support of \(x\) separately inside and outside the support of \(z\). The two resulting binomial coefficients dominate central binomial coefficients on shorter intervals. The total shortening is \(\max(|2i-n|,|2j-n|)\) for the two summand weights. Each deleted point can destroy at most two ordered representations of a fixed sum. [Layer count](popular-sum-perturbations/Green51ShellRepresentationCount.lean) · [Finite transfer](popular-sum-perturbations/Green51PopularShellTransfer.lean)

The exponential moment of the signed Hamming weight gives a trimming loss of at most \(2/(n+1)^2\) in density. The symmetric theorem applies to the surviving layers with room to increase \(C\) slightly within the same codimension window. Hamming balls with zero edits give the matching obstruction. Sanders and Wolf studied popular difference sets of binary cubes. The result here concerns near-half density and approximations by unions of weight layers. [Density estimate](popular-sum-perturbations/Green51CentralShellCutoff.lean) · [Symmetric threshold](SHARP-RADIAL-CODIMENSION.md) · [Sanders, *Popular difference sets*](https://combinatorialpress.com/article/ojac/vol5/Sanders1_2010.pdf)

Direct XOR addition checked the layer intersection numbers at 4,356 ordered weight and distance triples in dimensions zero through ten. A further 405 tests in dimensions 12, 14 and 16 checked representation loss after deletions, including 310 cases where a pair of retained shells supplied a sum.

Run `lake env python3 "$NOTEBOOK/scripts/replay-research" Green51SharpPopularCodimension` in the pinned Formal Conjectures Lake environment. [Canonical Green 51](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/51.lean)
