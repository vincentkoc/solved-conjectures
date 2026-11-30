# Dyadic factors of the finite Jones polynomial

For every positive degree \(j=2^h d\) with \(d\) odd and every natural constant \(m\equiv2\pmod4\), the polynomial \(P_{m,j}=m+X+\cdots+X^j\) is squarefree over \(\mathbb Q_2\). It has exactly
\[
\sum_{v\mid d}\frac{\varphi(v)}{\operatorname{ord}_v(2)}+\mathbf1_{h>0}
\]
monic irreducible factors there. The convention is \(\operatorname{ord}_1(2)=1\). Every odd Jones parameter \(t\) gives such a constant, including \(t=1\), by \(3m=2(2^t+1)\). [Factor count](CunninghamJonesFactorCountFormula.lean) · [Jones specialization](CunninghamJonesDyadicSpecialization.lean)

Each distinct binary irreducible factor of \(\bar P\) corresponds to a unique monic irreducible of \(P\) over \(\mathbb Q_2\). Its integral lift reduces to the entire power of the binary factor in \(\bar P\), and its degree is the degree of that power. The factor for \(X\) has degree one. The factor for \(X-1\) occurs exactly when \(h>0\) and has degree \(2^h-1\). Every other irreducible \(g\mid X^d-1\) gives a factor of degree \(2^h\deg(g)\). For example, at degree 12 the degrees are 1, 3 and 8, independently of the constant in its congruence class. [Correspondence](CunninghamJonesFiniteDyadicDegrees.lean) · [Binary multiplicities](CunninghamJonesDyadicBlockMultiplicities.lean) · [Support](CunninghamJonesFiniteFactorCensus.lean)

## Proof

Multiplication by \(X-1\) gives \((X-1)\bar P=X(X^d-1)^{2^h}\) over the binary field. The polynomial \(X^d-1\) is squarefree. If a binary irreducible divides the reductions of two complementary integral factors, a calculation modulo four first forces it to divide \(X-1\), except for the simple root at zero. When \(j\equiv0\pmod4\) such a common factor would make \(P(1)=m+j\) divisible by four. When \(j\equiv2\pmod4\) the binary multiplicity of \(X-1\) in \(\bar P\) is one. Hence complementary factors have coprime reductions in every degree. [Second-order calculation](CunninghamJonesFiniteWildResidues.lean) · [Separation](CunninghamJonesFiniteBinaryBlocks.lean)

Conversely, for an integral monic factor and an irreducible divisor of its reduction, the resultant with an integer lift of that divisor is even. Its root-product formula produces a root where the lift has norm below one. Conjugacy preserves that norm. A binary Bézout identity prevents lifts of distinct coprime factors from both having norm below one at the same integral root. Each local irreducible therefore reduces to a single primary power. Gauss's lemma supplies the monic integral factors, and factorization of \(X^d-1\) into its cyclotomic layers gives the count. [Root lifting](CunninghamJonesLocalPrimaryReduction.lean) · [Integral factor product](CunninghamJonesIntegralFactorTransfer.lean) · [Primary powers](CunninghamJonesPrimaryPowerIdentity.lean)

For a root \(z\) belonging to a block \(g\mid X^d-1\) other than \(X-1\), the dyadic norm satisfies \(|z^d-1|^{2^h}=1/2\). For a block above the linear residue of an integer \(c\), \(|z-c|^{\deg q}=|P(c)|\), where \(q\) is its local irreducible factor. In particular the formula at 1 accommodates the dependence of \(v_2(m+j)\) on \(m\) when \(j\equiv2\pmod4\). [Nonlinear classes](CunninghamJonesFiniteWildClass.lean) · [Linear classes](CunninghamJonesLinearClassNorms.lean)

This computes the finite polynomial's local factorization degrees. A reducible polynomial over \(\mathbb Q_2\) may be irreducible over \(\mathbb Q\). Jones's polynomial connection and both DeepMind exact-chain infinitude questions concern different assertions. [Jones's paper](https://arxiv.org/abs/1104.1579) · [Pinned chain predicates](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean)

Independent modular enumeration checked all degrees 1 through 18, testing 582,534 possible monic divisors modulo four. The 146 divisor–complement pairs obtained had exactly the predicted reductions. The reduction uniquely identified the divisor in every tested degree.

The live DeepMind source matched its pinned blob. The two conjectures there ask for infinitely many exact integer chains. The matching Left to Solve entries concerned sequence or nested chain statements. Searches in Open Math Agents and the notebook found no matching finite dyadic factor census. The earlier notebook bound counts factors of the limiting polynomial. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Statement pull request](https://github.com/google-deepmind/formal-conjectures/pull/4770) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind) · [Limiting polynomial](AllDegreeWindow.md)

A clean Lean 4.33.1 build and independent kernel replay checked 60 notebook modules against 282 pinned Formal Conjectures sources. The 197 axiom reports covered all 70 named declarations and included two axiom-free reports. The other reports used only `propext`, `Classical.choice` and `Quot.sound`. The comparison unfolded both exact-chain predicates and the specialized finite polynomial.

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" CunninghamJonesFactorCountFormula)
~~~

Codex assisted with the formalization.
