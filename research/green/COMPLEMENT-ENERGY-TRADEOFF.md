# Basis size and excess translate representations

Let \(B+B=B+C=G\) in a finite abelian group of order \(n\). Write \(b=|B|\), \(c=|C|\), and \(e=bc-n\). Every residue has at least one mixed representation, so \(e\) counts the representations beyond the first. Suppose each element of \(G\) has at most \(k\) preimages under doubling. For real parameters \(t,u\ge1\) satisfying \(b^2+b-2n\le tb\) and \(e\le ub\),
\[
 b\le 65536\max\{(k+1)t^4,\ t^2u^3\}.
\]
The two terms distinguish the cost of a large basis from the cost of overlapping translates. Cyclic groups allow \(k=2\), including even orders. [Two-parameter theorem](Green33BasisComplementEnergyTradeoff.lean) · [Cyclic specialization](Green33CyclicTwoCostGap.lean)

In particular, a cover with \(e\le b\), including an exact tiling, has \(b\le65536(k+1)t^4\). In the opposite direction, if \(b>65536(k+1)t^4\) then \(b^4\le65536t^2e^3\). Thus a family with bounded doubling fibers and \(b^2=2n+O(b)\) requires at least a constant times \(b^{4/3}\) extra mixed representations. These conclusions strengthen the earlier sixth-power joint bound. Relative overcoverage \(e/n\to0\) is still possible at this scale. [Near-tilings](Green33BasisComplementEnergyTradeoff.lean) · [Absolute overcoverage](Green33ForcedMixedOvercoverage.lean) · [Earlier joint bound](JOINT-COMPLEMENT-EXCESS.md)

## Exceptional pairs and additive energy

Let \(r\) be the maximum number of ordered representations as a sum in \(B+B\), attained at \(s\). Let \(F\) count the pairs \((v,w)\in C^2\) for which \(s+v-w\in 2\cdot B=\{2a:a\in B\}\). If \(\mathcal E(S)\) denotes the number of ordered quadruples in \(S^4\) with equal opposite-pair sums, then
\[
 F^4\le c^5\,\mathcal E(2\cdot B)
       \le kc^5\,\mathcal E(B),\qquad
 \mathcal E(B)\le 2b^2+r(b^2+b-2n).
\]
For the first inequality, map an exceptional pair to \((s+v-w,w)\). These pairs in \((2\cdot B)\times C\) have sums in \(s+C\). Two Cauchy–Schwarz estimates and \(\mathcal E(C)\le c^3\) give the bound. For the second inequality, lift pairs of doubled elements into \(B^2\), group their sums by their doubles and apply Cauchy–Schwarz in each fiber. The last bound counts ordered and diagonal pairs in each self-sum row of the basis. [Mixed moments](Green33ComplementMixedMoments.lean) · [Doubling and the basis energy budget](Green33DoubledBasisEnergy.lean)

The averaged three-term convolution bounds \(cr\) by the sum of a basis-size error, a mixed-overlap error and \(F\). If the exceptional-pair term dominates, the energy estimate forces \(b\le46656kt^4\). If the mixed-overlap term dominates, the intersection bound \(m^2\le m+2e\) gives the term of order \(t^2u^3\). Here \(m\) is the largest number of mixed representations of a difference. The proof keeps the finite constants in both cases. [Averaged convolution](Green33ComplementAveragedRows.lean) · [Translate-intersection bound](Green33ComplementTranslationLoss.lean) · [Power estimates](Green33SeparateExcessPowers.lean)

## Three consecutive classes modulo five

Take an ordinary cyclic basis \(A\) of \(\mathbb Z/(5n)\) supported over the labels \(0,1,2\) modulo five. If \(|A|\le\tfrac52\sqrt{2n}+h\) with \(h\ge0\), put \(t=1+4h/3\) and \(u=h+2\). Then
\[
 2n\le\bigl[65536\max\{3t^4,t^2u^3\}\bigr]^2+2.
\]
Thus the additive gap must grow at least on the scale \(n^{1/10}\), up to absolute constants and an additive constant. The exact kernel reduction supplies \(2b+c\le |A|\). The tangent inequality \(2\sqrt{2n}\le b+2c\) converts that budget into the displayed \(t,u\). The restriction to three consecutive quotient labels leaves the unrestricted Green 33 leading-coefficient question open. [Supported cyclic theorem](Green33CyclicTwoCostGap.lean) · [Exact reduction](FIVE-CLASS-COMPLEMENTS.md) · [Pinned Green 33](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean)

Independent enumeration tested the exceptional-pair and energy inequalities on 71,523 cover pairs containing zero in each set, over cyclic orders seven and eight and the product groups of types \((2,2),(2,3),(2,4),(2,2,2),(3,3)\). The focused replay target is **Green33CyclicTwoCostGap**. The 45-module closure used 7 fresh kernel replays and 38 dependency-closed receipts. All 207 named declaration reports, including 13 in the six new modules, used only standard Lean axioms. Seven additional reports accompanied the pinned statement comparison. Codex assisted with formalization and verification. [Notebook replay](../README.md#replay)
