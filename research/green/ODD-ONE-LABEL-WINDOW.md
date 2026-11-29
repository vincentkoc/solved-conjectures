# One-deletion rigidity at odd cyclic orders

For every sufficiently large odd \(q\), let \(A+A=\mathbb Z/q\mathbb Z\) and \(k=|A|\). If
\[
                 k-\sqrt{2q}\ \le\ 1+5\cdot10^{-14},
\]
then some reflection \(a\mapsto c-a\) preserves a subset of \(A\) of size at least \(k-1\). The subset is explicitly \(C=A\cap(c-A)\). Deleting one label can lose coverage. The previous cyclic estimate gives exact reflection in every fixed window strictly below one. [Odd-order theorem](Green33OddOneLabelWindow.lean) · [Earlier one-label estimate](ONE-LABEL-WINDOW.md)

At any cyclic order the finite alternative applies for \(k\ge10^{216}\). If every reflection misses at least two labels and \(k^2-2q\le(2+10^{-13})k\), there are a center \(c\), a residual label \(b\) and an even-index subgroup \(H\) with
\[
  0.9\sqrt k\le |H|\le1.25\sqrt k,\qquad
  0.999998\sqrt k\le u\le1.00001\sqrt k,\qquad u=|A\setminus C|.
\]
At least \(15u/16\) residual labels lie in \(b+H\), and \(2b-c\notin H\). In particular \(2|H|\mid q\). Odd \(q\) excludes this alternative. The constants provide an explicit positive margin beyond one. [Subgroup obstruction](Green33OddResidualStructure.lean) · [Finite size alternative](Green33OddOneLabelWindow.lean)

## How the subgroup arises

Put \(U=A\setminus C\). Write \(r_S(s)\) for the ordered pair count from \(S\) at \(s\), allowing diagonal pairs. Retain the contribution \(P\) to \(\sum_s r_C(s)r_U(s)\) from off-center fibers with large core counts and long-order shifts \(s-c\). If \(D\) is the maximum core difference count at a long shift and \(V\) is the residual mass on high off-center fibers, then \(P\le DV\) and \(V\le u^2\). The joint pair budget gives \(P\ge(1-10^{-12})ku\) and \(D^2+V\le(2+10^{-12})k\). Near equality forces \(u\) close to \(\sqrt k\). [Mass and truncation](Green33OddResidualMass.lean) · [Joint certificate](Green33OddResidualCertificate.lean) · [Error estimates](Green33OddResidualErrors.lean)

Let \(Y\) contain the off-center \(s\) with \(64r_C(s)\ge63u\). Reflection about \(c\) on sum fibers, \(s\mapsto2c-s\), preserves \(Y\). Charging the core and residual counts together gives \(|Y|\le17u/16\), while at most \(u^2/256\) ordered residual sums miss \(Y\). Take \(B\subset U\) to consist of labels whose translates of \(U\) miss \(Y\) at most \(u/16\) times. Then \(|B|\ge15u/16\); overlap of the good translates bounds \(13|B-B|\le16u\). [Target cost](Green33OddResidualTarget.lean) · [Concentration](Green33OddResidualConcentration.lean) · [Good translates](Green33OddResidualGoodShifts.lean)

The strict inequality \(2|B-B|<3|B|\) puts \(H=B-B\) under the classical three-halves small-doubling argument. For \(b\in B\), more than half of \(Y\) lies in \(b+B\). Two elements there sum to \(2c\), giving \(2(2b-c)\in H\). If \(2b-c\) belonged to \(H\), the disjoint sets \(B\) and \(c-B\) would both fit in \(b+H\), contrary to \(2|B|>|H|\). Thus the quotient has a nonzero element of order two. The notebook gives the difference-set argument directly. Mathlib also formalizes the small product-set theorem. [Difference-set proof](Green33OddResidualDifferences.lean) · [Quotient witness](Green33OddResidualQuotient.lean) · [Tao on the three-halves theorem](https://terrytao.wordpress.com/2009/11/10/an-elementary-non-commutative-freiman-theorem/) · [Pinned Mathlib treatment](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/Additive/VerySmallDoubling.lean)

The parity distinction already occurs in the residual lemma. In a cyclic group of order divisible by four, take \(U\) to be the class \(1\bmod 4\), \(Y\) the class \(2\bmod 4\), and \(c=0\). Then \(|Y|=|U|\), \(Y=-Y\), and every residual sum lies in \(Y\). This example concerns \(U,Y\) alone. Finite enumeration also checked 9,832 residual sets at odd cyclic orders through 17 with normalized center zero, optimizing the symmetric target under the size cap.

## Relation to Green 33

Green asks for unbounded orders and arbitrarily small **relative** error in \(k/\sqrt q\). That permits unbounded additive excess. The formal equivalence splits potential witnesses into those admitting a reflection with at most one unmatched label and those satisfying the finite cost or divisor alternative. Its left side is definitionally equal to the pinned theorem type. Green 33 remains open. Haanpää studies ordinary and strict sum covers of finite abelian groups. Here the hypothesis is ordinary full coverage and the conclusion describes the given basis. [Canonical declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean#L43-L49) · [DeepMind tracker](https://github.com/google-deepmind/formal-conjectures/issues/1589) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/3613) · [Haanpää](https://cs.uwaterloo.ca/journals/JIS/VOL7/Haanpaa/haanpaa.html)

The scoped Lean 4.33.1 replay of **Green33OddOneLabelWindow** checks 37 notebook modules. All 24 new public axiom reports use only **propext**, **Classical.choice** or **Quot.sound**. Codex assisted with the formalization. [Replay instructions](../README.md#replay)
