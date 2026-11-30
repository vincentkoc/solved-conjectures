# Galois groups of the exponential Jones family

Fix a degree \(n\ge2\). For all sufficiently large odd \(t\), the Galois group over \(\mathbb Q\) of
\[
X+X^2+\cdots+X^n+2(2^t+1)/3
\]
acts as the full symmetric group on its \(n\) roots. The Lean declaration takes Dèbes’s one-variable specialization theorem as an explicit input. It requires only irreducibility of specializations of suitable polynomials. The group calculation, construction of the resolvent, and reduction to that input are proved in Lean. The exceptional exponents can depend on the degree. The two upstream prime-chain infinitude statements remain open. [Arithmetic theorem](CunninghamJonesExponentialGalois.lean) · [Dèbes](https://www.sciencedirect.com/science/article/pii/0022314X9290018K) · [Unary specialization formulation, introduction](https://link.springer.com/article/10.1007/s00209-025-03717-7) · [Pinned upstream conjectures](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean)

The generic degree and exponential irreducibility used below were proved in the [geometric Jones result](https://github.com/vincentkoc/solved-conjectures/pull/1129).

Let \(g=1+X+\cdots+X^n\) and \(K\) be any algebraically closed field of characteristic zero. For every \(d>0\), the splitting field of \(T^d+(3/2)(g(X)-1/3)\) over \(K(T)\) has degree \(n!\), and its action on roots is the full symmetric group. To prove this, complete the original parameter field at \(g=1/3\). All the roots of this fibre are simple. Hensel lifting puts each branch in the same power series ring, so the entire splitting field embeds into its fraction field. In this embedding the exponential parameter is \(-3/2\) times a uniformizer. Its \(d\)-th radical remains irreducible by Eisenstein. Computing the degree of the compositum in both orders now preserves the splitting degree after adjoining that radical. [Regular fibre](CunninghamJonesUnramifiedFibre.lean) · [Local radical](CunninghamJonesRegularRadicalDegree.lean) · [Compositum comparison](CunninghamJonesCompositumDegree.lean) · [Full power-pullback group](CunninghamJonesFullPullbackGroup.lean)

For the arithmetic step, choose one integer \(M\le n(n!)^2\) whose weighted root sums distinguish all root orderings on the first generic fibre. The associated monic resolvent of degree \(n!\) commutes with change of coefficient ring. Its separability persists under \(T\mapsto T^d\). An automorphism fixing a separated ordering fixes every root, so its minimal polynomial has degree equal to the splitting degree. Thus all power pullbacks of this one resolvent are absolutely irreducible. Dèbes’s theorem gives eventual irreducibility of the resolvent at \(2^t\). Applying the same theorem to the original family gives separability at those exponents. The degree test then gives the claimed group for the actual integer coefficient polynomial. [Resolvent](CunninghamJonesOrderingResolvent.lean) · [Degree test](CunninghamJonesResolventDegreeTest.lean) · [Uniform certificate](CunninghamJonesOrderingPullbacks.lean) · [Bounded separator used in the proof](../../erdos/478/Erdos478ResolventSeparator.lean)

As a finite comparison, exact rational Galois groups were computed for degrees 2 through 6 and odd exponents from 1 through 25. Of the 65 inputs, 63 had the full symmetric group. The degree-three input at \(t=3\) and the degree-five input at \(t=5\) were reducible. The theorem gives no effective cutoff.

A clean Lean 4.33.1 replay rebuilt and kernel-checked 37 notebook modules and verified 282 pinned DeepMind sources. The canonical comparison audited all 81 named declarations. Across 150 axiom reports, two declarations were axiom-free and the others used only `propext`, `Classical.choice` and `Quot.sound`. The unary specialization theorem enters as an explicit hypothesis.

Live duplicate checks covered the [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/4755), its [statement PR](https://github.com/google-deepmind/formal-conjectures/pull/4770), [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind) and [Open Math Agents](https://github.com/lefttosolve2/open-math-agents). The earlier personal result proves irreducibility after power pullback. Here the full splitting degree survives every power substitution.

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" CunninghamJonesExponentialGalois)
~~~

Codex assisted with the formalization.
