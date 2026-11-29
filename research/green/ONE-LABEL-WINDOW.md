# A one-label gap for asymmetric cyclic bases

Let \(A+A=\mathbb Z/q\mathbb Z\), let \(k=|A|\), and suppose no reflection \(a\mapsto c-a\) preserves \(A\). Then
\[
 k^2-2q\ \ge\ 2k-1024k^{11/12},
 \qquad
 k-\sqrt{2q}\ \ge\ 1-1024k^{-1/12}.
\]
Consequently, for every fixed \(\delta<1\), every full basis with \(k-\sqrt{2q}\le\delta\) has an exact reflection at all sufficiently large cyclic orders. The finite bounds allow every positive modulus and include diagonal sums. The explicit error coefficient comes from coarse estimates. Sharpness of the leading one-label cost is open. [Finite power bound](Green33LongShiftPowerLoss.lean) · [One-label window](Green33OneLabelWindow.lean)

**Almost every modulus at the rounded scale.** Among \(1\le q\le N\), at most \(32768N^{23/24}\) admit even one asymmetric full basis with \(k\le\lceil\sqrt{2q}\rceil\). Thus on a density-one set of moduli every full basis meeting that size bound is symmetric. For an exceptional modulus,
\[
          (k-1)^2\le 2q\le (k-1)^2+1024k^{11/12}.
\]
Encoding \(q\) by \(k\) and the integer \(2q-(k-1)^2\) gives the counting estimate. This counts moduli admitting an asymmetric witness. Existence of a basis at the rounded bound is a separate question. [Finite rectangle, power bound and density limit](Green33OneLabelExceptionalOrders.lean)

## How the same pair surplus pays for both counts

Fix a reflection center \(c\), put \(C=A\cap(c-A)\), and let \(U=A\setminus C\), \(u=|U|\), \(g=k^2-2q\). Write \(x_s=r_C(s)\) and \(y_s=r_U(s)\) for ordered sum counts. A hole of \(C+C\) and its reflection about \(2c\) must both be supplied by the other labels. Outside \(U+U\) and its reflected image, the two mixed representations give an ordered pair in each of \(C\) and \(U\) with the same sum. Hence
\[
          2ku\le g+5u^2+2+2Q,\qquad Q=\sum_s x_s y_s .
\]
[Weighted count of the holes](Green33LongShiftCoreMass.lean)

Choose a largest core difference count \(D\) among shifts of order greater than \(L\). The corresponding shift \(t\) has \(D\) starts \(a\) with \(a,a-t\in C\). Two distinct starts determine a sum \(s=a+b-t\). At most \(D\) ordered pairs of distinct starts contribute to the center. Off center write \(X_s\) for their incidence count and \(W_s=2(R_A(s)-1)\), with \(R_A\) the unordered sum count. When \(x_s\le L\) the starts cannot saturate the entire sum fiber. Saturation would make that fiber invariant under \(t\) and give it at least \(\operatorname{ord}(t)>L\) elements. Swapping the starts makes \(X_s\) even, so \(X_s\le W_s\). At high fibers \(X_s+y_s\le W_s+2\), since the core and residual representations are disjoint. For the \(h\) high off-center fibers let \(V\) denote the sum of their residual counts. Then
\[
 D(D-2)+V\le g+u+2+2h,\qquad (L-2)h\le g+u+2 .
\]
[Long-order orbit](Green33LongShiftFibers.lean) · [Joint pair budget](Green33LongShiftJointBudget.lean)

At most \(L^2\) cyclic shifts have order at most \(L\). If \(M\) is the largest off-zero difference count of \(A\), this gives \(Q\le Lu^2+L^2Mu+DV\). Since \(V\le u^2\), the inequality \(2DV\le u(D^2+V)\) lets the single pair budget control the main term. The finite certificate holds for every center when \(1\le L<q\). [Cyclic splitting estimate](Green33LongShiftCyclicBudget.lean) · [Finite certificate](Green33LongShiftCertificate.lean)

It suffices to consider \(g\le 2k\). The earlier polynomial reflection and local difference bounds supply a center with \(u=O(k^{5/6})\) and \(M=O(\sqrt k)\). If \(u=1\), the earlier core bound gives \(2k\le g+O(\sqrt k)\) directly. When \(u\ge2\), it gives \(k\le(2M+7)u\). Taking \(L=\lceil k^{1/12}\rceil+3\) in the finite certificate then yields the displayed error term. The preceding exact symmetry window over all finite abelian groups has threshold \((3+\sqrt{41})/16\). The cyclic improvement uses the bound on the number of short-order shifts. [Earlier finite bounds and window](ASYMMETRIC-ORDER-GAP.md) · [Power estimate](Green33LongShiftPowerLoss.lean)

## Scope and verification

Green asks for unbounded cyclic moduli with \(k/\sqrt q\to\sqrt2\). A fixed additive window is a stronger requirement, and a zero-density exceptional set can still be unbounded. The formal alternative keeps the complete original quantifiers. Either symmetric bases approach the endpoint, or asymmetric bases approach it while satisfying the finite one-label estimate. The Lean type of its left side matches the pinned **Green33.green_33** declaration. Neither alternative is established. [Cyclic alternatives](Green33OneLabelAlternatives.lean) · [Pinned Green 33](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean#L43-L49)

Haanpää treats ordinary and strict finite abelian covers. Bevan, Erskine and Lewis obtain ordinary cyclic bases from directed circulant constructions. Here the hypothesis is ordinary full coverage and the conclusion concerns the internal reflection of the given basis. The notebook’s earlier translate-overlap estimate supplies the global bound on \(M\). [Haanpää](https://cs.uwaterloo.ca/journals/JIS/VOL7/Haanpaa/haanpaa.html) · [Bevan, Erskine and Lewis](https://arxiv.org/abs/1506.04962) · [Translate overlap](TRANSLATE-OVERLAP.md)

Enumeration through order 13 checked the joint inequality on 6,884 asymmetric full bases and the small-fiber saving at 77,852 pairs of a chosen maximizing center and a nonzero shift. The scoped Lean 4.33.1 replay of **Green33OneLabelAlternatives** independently checks 31 notebook modules. All 25 new axiom reports use at most **propext**, **Classical.choice** and **Quot.sound**. Codex assisted with the formalization. [Replay instructions](../README.md#replay)
