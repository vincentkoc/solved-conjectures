# Galois groups of the positive Jones quartic shifts

For \(m\) a positive integer, put \(P_m=X^4+X^3+X^2+X+m\). Its Galois group over \(\mathbb Q\) is cyclic of order four at \(m=1\), the Klein four-group at \(m=12\), and the full symmetric group on the four roots at every other shift. For every positive odd \(t\), the Jones constant \(2(2^t+1)/3\) gives the full symmetric group, including \(t=1\). [Classification](CunninghamJonesQuarticClassification.lean) · [Jones parameters](CunninghamJonesQuarticShiftGroups.lean) · [Earlier irreducibility classification](https://github.com/vincentkoc/solved-conjectures/pull/418)

Jones's Conjecture 4.1 concerns integer polynomial factorization across all degrees. The two pinned DeepMind declarations instead ask for infinitely many integer prime-chain seeds of each exact length. This result classifies the degree-four splitting fields by their Galois groups. Both prime-chain conjectures and the other polynomial degrees retain their separate scope. [Jones, Conjecture 4.1](https://arxiv.org/pdf/1104.1579#page=7) · [Pinned exact-chain declarations](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean)

## The cubic resolvent

The three ways of pairing the four roots give resolvent roots \(ab+cd,ac+bd,ad+bc\). The cubic is \(Y^3-Y^2+(1-4m)Y+3m-1\). At any rational root \(y\), monicity gives \(y\in\mathbb Z\) and
\[
 (4y-3)(16y^2-4y+13-64m)=25.
\]
The only possibilities for \((m,y)\) are \((0,1),(1,2),(12,7)\). The squared Vandermonde of the three resolvent roots is \(D=256m^3-203m^2+88m-16\). None of its residues modulo 64 is a square for any integer \(m\). [Integral obstruction](CunninghamJonesQuarticSquareClass.lean) · [Resolvent](CunninghamJonesQuarticResolvent.lean) · [Vandermonde identity](CunninghamJonesQuarticVieta.lean)

At every positive shift outside 1 and 12, both polynomials are irreducible. The splitting field contains a root of the cubic and \(\sqrt D\), so its degree is divisible by three and it contains the quadratic field \(L=\mathbb Q(\sqrt D)\). Neither polynomial can have a root in \(L\). A factorization of the quartic into two monic quadratics over \(L\) would supply a root of the resolvent in \(L\). The quartic therefore remains irreducible over \(L\), and the splitting degree over \(\mathbb Q\) is divisible by eight. The faithful action on four roots bounds this degree by 24. It is exactly 24 and every permutation occurs. [Quadratic extensions](CunninghamJonesQuarticQuadraticField.lean) · [Factorization test](CunninghamJonesQuarticExtensionTest.lean) · [Full root action](CunninghamJonesQuarticSplitting.lean)

At one, \(P_1=\Phi_5\). At twelve the factors are \(X^2+3X+4\) and \(X^2-2X+3\), giving radicals with squares \(-7\) and \(-2\). Their sum has irreducible polynomial \(X^4+18X^2+25\), forcing splitting degree at least four. Restriction embeds the group in a product of two groups of order at most two. [Cyclotomic exception](CunninghamJonesQuarticCyclotomic.lean) · [Primitive element](CunninghamJonesQuarticBiquadratic.lean) · [Restriction to both factors](CunninghamJonesQuarticTwoGroups.lean)

An independent factorization-pattern check covered \(1\le m\le512\). For each of the 510 shifts outside the two exceptions it found squarefree reductions with cycle types \((1,3)\) and \((4)\). Every witness prime was at most 47.

Independent Lean 4.33.1 kernel replay checked 23 notebook modules. The audit matched 51 named declarations. Two of the 119 axiom reports were axiom-free. The others used only `propext`, `Classical.choice` and `Quot.sound`. All 282 recursively resolved Formal Conjectures sources matched the pin. Live checks located the earlier irreducibility classification and both canonical chain questions. [Earlier classification](https://github.com/vincentkoc/solved-conjectures/pull/418) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/4770) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents)

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" CunninghamJonesQuarticClassification)
~~~

Codex assisted with the formalization.
