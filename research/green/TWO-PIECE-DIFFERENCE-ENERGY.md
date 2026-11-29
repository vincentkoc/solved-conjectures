# Difference counts in a two-piece cyclic basis

Suppose cyclic orders \(q\) tend to infinity and \(A=I\sqcup J\) covers all but \(o(q)\) residues by ordinary sums. Assume \(|A|/\sqrt q\to\sqrt2\) and each piece has at most a fixed \(M\) ordered representations of any sum. Then almost every nonzero difference occurs **exactly twice** in \(A\). The pairs fall into two classes of equal asymptotic density.

| Ordered pairs representing the difference | Number of residues |
| --- | --- |
| One pair in \(I^2\), one in \(J^2\) | \(q/2+o(q)\) |
| Both pairs cross between \(I\) and \(J\) | \(q/2+o(q)\) |
| All other nonzero differences | \(o(q)\) |

Each piece has \((1/\sqrt2+o(1))\sqrt q\) elements. The ordered additive energy, the number of quadruples in \(A^4\) with \(a+b=c+d\), is \((6+o(1))q\). Crossing pairs include both orientations. The theorem imposes the cap only on the pieces, so it applies to two disjoint Sidon pieces (\(M=2\)) and allows unbounded sum multiplicities in the union. [Fixed-cap theorem](Green33BipartiteCritical.lean) · [Two density limits](Green33BipartiteHalves.lean) · [Energy and size limits](Green33BipartiteLimit.lean)

## A finite bound with local weights

In any finite abelian group write \(k=|A|\), \(h=q-|A+A|\), and let \(r_B(s)\) and \(d_B(t)\) count ordered sums and differences in \(B\). Define
\[
 V=\sum_{t\ne0}(d_A(t)-2)^2,\qquad
 \Delta=\sum_{t\ne0}(d_I(t)-d_J(t))^2,\qquad
 L=\sum_s\max(r_I(s),r_J(s))\,(r_A(s)-2)_+ .
\]
Every disjoint partition satisfies
\[
 V+\Delta\ \le\ 7k+4h+4L .
\]
Hence the limiting profile holds whenever \(L=o(q)\). For cap \(M\), one has \(L\le 2ME\), where \(E=k(k+1)/2-|A+A|\) counts excess unordered pairs, including the diagonal. In particular \(M\) may grow provided \(ME=o(q)\). At the stated density \(E=o(q)\), so every fixed cap qualifies. [Weighted and capped bounds](Green33BipartiteCertificate.lean) · [Diagonal accounting](Green33BipartiteTailCharge.lean)

For the proof, write \(x=r_I(s)\), \(y=r_J(s)\), \(z=|\{(i,j)\in I\times J:i+j=s\}|\) and \(R=x+y+2z\). The pointwise inequality
\[
 R^2+2(x^2+y^2)\le 6(x+y)+4z^2+4\max(x,y)(R-2)_+
\]
preserves the mixed term even where \(z\) is large. Summing it and using \(\sum_s z^2=\sum_t d_I(t)d_J(t)\) recovers the squared difference discrepancy. Integrality bounds the part-size imbalance by \((|I|-|J|)^2\le\Delta+k\). The mass of nonzero ordered differences in \(I\) is exactly \(|I|(|I|-1)\). Comparing it to the first row of the table costs at most \(3(V+\Delta)\), which gives that row's density even in the presence of large exceptional fibers. [Pointwise inequality](Green33BipartiteEnergyCaps.lean) · [Mixed energy identity](Green33BipartiteMixedEnergy.lean) · [Off-zero moments](Green33BipartiteMoments.lean)

## Relation to Green 33

For each positive tolerance and each fixed cap, the exact witnesses in Green 33 can equivalently be required to have \((V+\Delta)/q\) below that tolerance **simultaneously for every partition satisfying the cap**. Lean checked that the left side of this equivalence is definitionally equal to the type of the pinned declaration. The theorem gives a necessary condition on two-piece constructions. The existence of optimal cyclic bases, and of such a partition for arbitrary witnesses, remains open. [Witness equivalence](Green33BipartiteWitnesses.lean) · [Pinned Green 33](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean#L43-L49)

Erdős and Freud constructed interval quasi-Sidon sets using reflected Sidon pieces. The notebook’s earlier half bound controls each Sidon subset of an arbitrary cyclic almost-cover. Its translation estimate controls the maximum nonzero difference on the scale \(\sqrt q\). Here the extra partition hypothesis determines the integer counts at almost every difference and the full limiting energy. [Erdős–Freud](https://doi.org/10.1016/0022-314X%2891%2990083-N) · [Sidon subset bound](SIDON-CORE-HALF.md) · [Translation overlaps](TRANSLATE-OVERLAP.md)

Direct enumeration verified the weighted finite bound for all 88,572 labeled disjoint partitions in cyclic orders 1 through 10, including empty parts. The focused independent kernel replay of **Green33BipartiteWitnesses** covers 11 notebook modules. All 25 axiom reports for the new declarations use at most **propext**, **Classical.choice** and **Quot.sound**. Codex assisted with the formalization. [Replay instructions](../README.md#replay)
