# Ordinary bases in every abelian group of order twice a square

Let \(G\) be any abelian group of order \(2m^2\), \(m\ge3\). If \(D+D=G\), allowing equal summands, then
\[
 |D|\ge 2m+1,\qquad |D|^2-2|G|\ge4m+1 .
\]
Both inequalities hold at every such order, independently of the isomorphism type. The cutoff is necessary. In the cyclic groups of orders two and eight, the full set and \(\{0,1,3,4\}\), respectively, attain size \(2m\). The cyclic specialization uses the ordinary sumset in Green 33. This one-element improvement on a specified order family leaves its normalized existence question open. [Abelian minimum](Green33AbelianSquareOrderMinimum.lean) · [Small witnesses](Green33EvenSquareOrders.lean) · [Pinned Green 33](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean)

The earlier cyclic result covered roots with at most two distinct prime divisors and gave a necessary prime-divisor inequality for other roots. The present lower bound covers every root from three onward and every abelian group of that order. [Earlier cyclic result](https://github.com/vincentkoc/solved-conjectures/pull/673)

## A finite reflection threshold

Write \(k=|D|,\ q=|G|\). If \(k^2\le2q+H\) and \(2k>5H+10\), then some \(c\) satisfies \(D=c-D\). The maximum representation count gives a center with \(u\le H+1\) unpaired elements. If \(u\ge1\), apply the centered moment at that same center with an off-zero difference cap \(B\). The ordered tail and the representation count at \(c\) bound the remaining contribution by \(H+u+2\), giving
\[
 (u+B)(2k-u-3)\le (u+2B+1)(H+u+2).
\]
Since \(u+2B+1\le2(u+B)\), we obtain \(2k\le2H+3u+7\le5H+10\). At \(q=2m^2\) the ordinary order bound gives \(k\ge2m\). Equality forces full reflection for every \(m\ge3\). [Finite criterion](Green33FiniteDefectReflection.lean) · [Maximum fiber](Green33ReflectionRigidity.lean) · [Centered moment](Green33AsymmetricMoments.lean)

## The projected multiset

At equality set \(k=2m\). The reflected torsion estimate and Cauchy's theorem give \(|G[2]|=2\). Twice the count of unordered representations of \(z\) is the ordered count plus the number of diagonal pairs. Outside the reflection center its surplus over two has total at most two. A surplus site \(s\) distinct from \(c\) must be fixed by \(z\mapsto2c-z\), hence \(2s=2c\). Projecting the labels to \(K=G/G[2]\), of order \(m^2\), merges the two sites. The resulting integral multiplicity mask \(A\) has total mass \(k\). In \(\mathbb Z[K]\) it satisfies
\[
 A^2+A^{(2)}=k\delta_{\bar c}+4J,\qquad J=\sum_{z\in K}\delta_z,
\]
where \(A^{(2)}\) pushes the coefficients forward under doubling. Further quotients preserve this form with a changed constant coefficient of \(J\). In odd-order quotients translation can put the exceptional site at zero. [Surplus count](Green33SquareOrderFoldedProfile.lean) · [Quotient law](Green33SquareOrderFoldedMasks.lean) · [Quotient size](Green33SquareOrderFoldedQuotient.lean) · [Recentered masks](Green33SquareOrderProjectedLaws.lean)

For every odd prime \(p\mid m\), an order-\(p\) quotient forces \(k=t(t+1)\) for some \(t\in\mathbb N\). More generally, if \(h(h+1)=k\) and an odd quotient \(Q\) has \(|Q|\mid h^2\), its centered mask equals \(h\delta_0+CJ_Q\), with \(|Q|C=h^2\). The proof inducts on the quotient order. Quotienting by a prime-order subgroup makes every fiber mass divisible by that prime. Frobenius yields nilpotence modulo \(p\) after discarding the constant mask. The doubling recurrence lifts a scalar residue modulo every \(p^a\), forcing all off-zero coefficients to agree over the integers. Divisibility by \(p\) selects \(h\) from the two roots. [Prime quotients](Green33SquareOrderPrimeQuotients.lean) · [Lifting](Green33SquareOrderAdicRigidity.lean) · [Integral conclusion](Green33SquareOrderHallSpike.lean) · [Mass bound](Green33SquareOrderRoots.lean)

For odd \(m\), write \(t+1=dj\) with \(d\) odd, \(d\mid m\) and \(j\in\{1,2\}\). Use \(h=-(t+1)\) in a quotient of order \(d^2\). Nonnegativity of its coefficient at zero gives \(d^2\le t+1=dj\). Thus \(d=1\), \(t+1\le2\), contradicting \(m\ge3\). For even \(m\), the folded group has a cyclic quotient of order four. The alternating sum of its four coefficients and the two quarter-period differences force \(k\) to be a perfect square. No product of two consecutive positive integers is a square. The remaining pure powers of two have cyclic ambient group by the torsion bound, so the cyclic tiling obstruction applies. [Odd roots](Green33SquareOrderOddDivisors.lean) · [Four coefficients](Green33SquareOrderFourCharacters.lean) · [Even roots](Green33SquareOrderEvenDivisors.lean) · [Powers of two](Green33SquareOrderPureBinary.lean)

## Degree and diameter

For every \(m\ge3\), an undirected abelian Cayley graph of degree at most \(2m-1\) and diameter at most two has order at most \(2m^2-2\). On groups of odd order the nonzero inverse-closed connection set has even size. On groups of even order the ordinary basis bound already applies, so the same two-vertex gap holds for directed abelian Cayley graphs of even order. The previous cyclic result supplies the sharp degree-five example on 16 vertices. [Degree bounds](Green33AbelianOddDegreeGap.lean) · [Cyclic example](Green33OddCirculantMooreBound.lean)

Dougherty and Faber give the abelian degree–diameter framework. Lewis gives the odd-degree counting bound \((d+1)^2/2\) in §14.2. Dalfó, Fiol, López and Ryan determine the case of one involution and two inverse pairs at every diameter in Proposition 3.1. Leung and Zhou's Corollary 1.3 concerns even degree \(d\ge6\) and radius-two Lee spheres. Zhang and Ge's distance-six classification treats a related group-ring identity at order \(2m^2+1\). These are comparisons of the stated hypotheses and orders. [Dougherty–Faber](https://arxiv.org/abs/math/9412223) · [Lewis](https://oro.open.ac.uk/79378/1/Thesis%20Robert%20R%20Lewis.pdf) · [Dalfó et al.](https://arxiv.org/abs/2006.02897) · [Leung–Zhou](https://arxiv.org/pdf/1808.08520#page=4) · [Zhang–Ge](https://arxiv.org/abs/2212.12212)

The focused Lean 4.33.1 replay starts at **Green33AbelianOddDegreeGap**, with 128 notebook modules. The replay freshly checked 31 modules, including all 25 new sources, and reused 97 dependency-closed receipts. All 44 named axiom reports for the new sources contain only standard axioms. The cyclic specializations use the pinned Green 33 sumset and normalization. A finite check enumerated all zero-containing six-element sets in both abelian groups of order 18, 6,188 per group, and found no basis. The same check found 18 zero-containing six-element bases in the cyclic group of order 19, all reflected. A separate count checked the folded identity on the full examples among 8,631 inverse-closed candidates in cyclic and product groups. Codex assisted with the formalization. [Replay](../README.md#replay)
