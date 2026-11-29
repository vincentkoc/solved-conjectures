# Joint excess for a cyclic basis and an additive complement

Let \(B+B=B+C=\mathbb Z/n\), with \(b=|B|\) and \(c=|C|\). Put
\[
 D=(b^2-2n)/b,\qquad E=(bc-n)/b.
\]
Then \(b\le[768(1+\max(D,E))]^6\). In particular \(\max(D,E)\) tends to infinity along **every** such family with \(b\to\infty\). This strengthens the earlier product tradeoff between two finite limiting excesses. The bound still permits both \(b/\sqrt n\to\sqrt2\) and \(bc/n\to1\). [Finite bound and joint divergence](Green33SimultaneousExcess.lean) · [Cyclic specialization](Green33CyclicComplementExcess.lean) · [Previous complement bound](FIVE-CLASS-COMPLEMENTS.md)

For the three consecutive labels \(0,1,2\) modulo five, take an ordinary basis \(A\) of \(\mathbb Z/(5n)\) supported above these labels. If \(h\ge0\) and \(|A|\le\tfrac52\sqrt{2n}+h\), then
\[
  2n\le [768(2h+3)]^{12}+2 .
\]
Thus the **additive** gap \(|A|-\tfrac52\sqrt{2n}\) tends to infinity with \(n\), including families with varying bases and arbitrary positive cofactors. This leaves the leading coefficient \(\sqrt{5/2}\), normalized by \(\sqrt{5n}\), possible. The proof applies the exact finite reduction \(2b+c\le |A|\) and bounds \(D,E\) by \(2(h+1)\). [Supported-basis theorem](Green33FiveClassGrowingGap.lean) · [Exact budget](Green33FiveCyclicComplements.lean) · [Pinned unrestricted Green 33](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean)

## The projection and surplus bounds

The finite-group argument allows any finite abelian group in which each doubling fiber has at most \(k\) elements. Its constant is \(256(k+1)\). Write \(e=bc-n\) for the **absolute** mixed surplus. Let \(R\) be the maximum number of ordered \(B+B\) representations, attained at \(s\), and \(m=\max_t |\{v\in C:t+v\in B\}|\). Restricting the mixed addition map to the square of a maximizing translated intersection gives \(m^2\le m+2e\), because the restricted sums factor through unordered pairs. [Translate intersection inequality](Green33ComplementTranslationLoss.lean)

Let \(F\) consist of ordered \((u,v)\in C^2\) with \(s+u-v=2a\) for some \(a\in B\). Write \(p\) for the number of distinct \(u+v\) on \(F\). The pairs \((u,-v)\) have both coordinates in sets of size \(c\), and their sums lie in \(2\cdot B-s=\{2a-s:a\in B\}\). Katz and Tao's three-projection estimate gives \(p^6\le c^8 b^3\). The formal proof keeps the separate cardinalities in their chain argument. Farnamfar gives smaller common-size exponents by entropy certificates, including a universal bound for abelian groups. The exponent \(11/6\) used here comes from Katz and Tao's elementary argument. [Katz–Tao, Theorem 1.1 and §3](https://arxiv.org/pdf/math/9906097) · [Four-vertex reconstruction](Green33ProjectionGraphPaths.lean) · [Separate-cardinality estimate](Green33RestrictedArithmeticProjections.lean) · [Farnamfar, Theorem 2](https://arxiv.org/abs/2611.19594)

Each exceptional edge gives a mixed pair \((a,v)\) with \(2(a+v)=s+u+v\). Choose one \(a\) per edge. Its mixed pair determines the original edge, and the possible \(a+v\) occupy at most \(kp\) residues. Since all residues are covered and the mixed addition map has total surplus \(e\), it follows that \(|F|\le kp+e\). Averaging the three-term representation identity at all \(s+u\), the diagonal contributes \(cR\) and an off-diagonal row outside \(F\) has at least two ordered representations. The average gives
\[
 c(2c+R)\le bc+me+|F|+2c.
\]
Combining this with the basis energy bound \((b-1)(b-2)\le(R-1)(b^2+b-2n)\) gives the sixth-power estimate. [Exceptional edges](Green33ComplementExceptionalRows.lean) · [Averaged row](Green33ComplementAveragedRows.lean) · [Energy inequality](Green33ReflectionRigidity.lean) · [Scalar estimate](Green33ProjectionPowerBudget.lean)

An independent enumeration tested the projection, maximal-intersection, exceptional-edge and averaged-row inequalities on 53,621 pairs of cyclic covers of orders one through nine, with both sets containing zero. The focused replay target is **Green33FiveClassGrowingGap**. Independent Lean 4.33.1 replay covered 42 modules. It freshly compiled and kernel-checked 26, including all eleven new modules with 21 named axiom reports. Sixteen unchanged modules matched earlier kernel receipts through their exact imports. The audit obtained 140 fresh reports, reused 58 and checked seven more in the direct comparison with the pinned declaration. Every report uses standard Lean axioms. Codex assisted with formalization and verification. [Replay instructions](../README.md#replay)
