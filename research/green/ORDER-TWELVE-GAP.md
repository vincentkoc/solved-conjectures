# A square-deficit lower bound at multiples of twelve

Write \(k=|A|\) for an ordinary additive two-basis of the cyclic group of order \(q\). If \(12\mid q\) and \(k\ge10^{216}\), then
\[
 k^2-2q \ \ge\ \frac{\sqrt{k}-\sqrt[4]{k}-9}{2}.
\]
In particular, for every \(\varepsilon>0\), every sufficiently large such basis has \(k^2-2q\ge(1/2-\varepsilon)\sqrt{k}\). The bound holds pointwise on this class of moduli and allows arbitrary bases. The same explicit inequality holds eventually, uniformly over all finite abelian groups admitting cyclic quotients of orders three and four, with \(|G|\) in place of \(q\). The explicit cutoff displayed above is for cyclic groups. [Finite and asymptotic bounds](Green33TwelveOrderLoss.lean)

Only finitely many orders divisible by twelve admit an **asymmetric** full basis with \(k\le\lceil\sqrt{2q}\rceil\). This includes the upper part of the rounding interval where the displayed square-deficit inequality alone allows such a basis. [Rounded-size theorem](Green33TwelveRoundedOrders.lean) · [Earlier count over all moduli](ROUNDED-ORDER-SIEVE.md)

## Two integral character estimates

First suppose \(C=c-C\), write \(m=|C|\), and allow \(h\) missing sums. Let \(B\) be the sum of the absolute values of the signed representation error. The previous group identity gives \(B\le m^2-2|G|+4h+4\). Testing against integral weights on a finite quotient avoids any choice of a half-center upstairs. [Signed error](Green33CoreSignedError.lean) · [Integral trace identity](Green33IntegralTraceBounds.lean)

- In the quotient of order three, translate the image to center zero. Its two nonzero fibers have the same size. The difference \(u\) of the zero and one nonzero fiber sizes satisfies \(|u(u+1)-m|\le B\). This extends the earlier exact-equality order-three calculation to arbitrary signed error. [Order-three window](Green33ApproximatePronic.lean) · [Earlier equality obstruction](Green33OrderThree.lean)
- For an odd center in the quotient of order four, the parity character gives \(2m\le B\). At an even center, center the image and sum the real order-four character to get an integer \(v\). The parity coefficient has absolute value at most \(\sqrt B\), and \(|v^2-m|\le B+\sqrt B\). [Order-four window](Green33ApproximateSquare.lean)

Choose \(w=\max(u,-u-1)\). Every square lies outside the open interval between \(w^2\) and \((w+1)^2\), so its distance from \(w(w+1)\) is at least \(w\). Together the two windows give \(w\le2B+\sqrt B\) and \(|w(w+1)-m|\le B\). If \(B<\sqrt m\), the second inequality forces \(\sqrt m\le w+1\). In either case \(2B\ge\sqrt m-\sqrt[4]m-1\). Substituting the signed error bound proves the displayed estimate with \(4h\) added to its left-hand deficit. For full asymmetric bases the earlier asymmetric order estimates are stronger at large cardinalities. [Separation from squares](Green33PronicSquareDistance.lean) · [Abelian asymmetric bound](Green33AsymmetricOrderGap.lean) · [Explicit cyclic bound](Green33SquareGap.lean)

For an asymmetric rounded cyclic basis at the explicit cutoff, the one-deletion theorem supplies a reflected core with \(m=k-1\), at most nine holes, and \(m^2\le2q\). Hence \(B\le40\). The same integer windows force \(w\le86\) and then \(m\le86\cdot87+40=7522\), which excludes every such witness. [Core-size bound and finite exceptional set](Green33TwelveRoundedOrders.lean)

## Sources and scope

Graham and Sloane study ordinary and strict modular two-bases. The ordinary convention permits the two summands to coincide. He and Zhou treat defect-one diameter-two abelian Cayley graphs of even degree, a related symmetric setting. The estimates above allow arbitrary full ordinary bases and use the signed error of their reflected case. The claimed coefficient is a lower bound. Its optimality and the Green 33 relative-error endpoint remain open in this notebook. [Graham and Sloane](https://doi.org/10.1137/0601045) · [He and Zhou](https://doi.org/10.1007/s10801-023-01241-7) · [Pinned Green 33 declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean#L43-L49) · [Statement issue](https://github.com/google-deepmind/formal-conjectures/issues/1589) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/3613)

Direct enumeration checked the signed identities on 24,215 reflected subsets at orders 12, 24 and 36, including 8,071 with odd center. The independent Lean 4.33.1 replay rooted at **Green33TwelveRoundedOrders** checks 62 notebook modules. The six proof files contain 16 axiom reports. Codex assisted with the formalization. [Replay instructions](../README.md#replay)
