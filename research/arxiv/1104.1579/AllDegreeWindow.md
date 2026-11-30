# A near-square Jones window across all positive degrees

For odd \(t\ge3\), write \(P_{t,j}(x)=2(2^t+1)/3+x+\cdots+x^j\) and \(L=\lfloor\log_2t\rfloor\). There is one set \(G\) of positive degrees of ordinary natural density one such that, for a relative-density-one set of odd parameters \(t\), all \(P_{t,j}\) with \(j\in G\) through the following cutoff are irreducible over \(\mathbb Q\):
\[
 j\le\left\lfloor L^2/2^{18000000\,v(\lfloor\log_2(L^2)\rfloor)^7}\right\rfloor,
 \qquad v(n)=2^{\lfloor\log_2 n/8\rfloor}.
\]
For every fixed real \(s<2\), the same degree set works through \(L^s\) for a relative-density-one set of odd \(t\). The earlier near-square theorem took degree density among odd integers. The new denominator counts every positive degree up to the endpoint. These are irreducibility statements about Jones's associated polynomials. Both unconditional integer-chain infinitude questions in the canonical file remain open. [All-degree theorem](CunninghamJonesAllDegreeWindow.lean) · [Earlier odd-degree theorem](NearSquareDegreeDensity.md) · [Jones's paper](https://arxiv.org/abs/1104.1579) · [Pinned Cunningham conjectures](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean)

## The uniform two-adic factor bound

Let \(j=2^h d\) with \(d\) odd. The number of distinct irreducible factors of the limiting polynomial \(H_j=3X^{j+1}-X-2\) over \(\mathbb Q_2\) is at most \(2+\Omega_{\mathbb F_2[X]}(X^d-1)\), where \(\Omega\) counts monic irreducible factors with multiplicity. The polynomial \(X^d-1\) is squarefree. The bound is independent of \(h\), although the binary reduction of \(H_j\) is \(X(X^d-1)^{2^h}\). [Factor count](CunninghamJonesWildFactorBound.lean) · [Binary root multiplicities](CunninghamJonesWildBinaryLayers.lean)

Choose a monic binary irreducible \(g\) dividing each integral factor's reduction. The factor \(X\) occurs once. If two factors share another \(g\) and \(j=2n\), choose a lift \(G\) and put \(z=X^n-1\). The product belongs to \((2,G)^2\), as does \(z^2+2z\). Subtracting \(3X(z^2+2z)\) from \(H_j\) gives \(2(X-1)\). Reducing a representation in \((2,G)^2\) modulo two and cancelling two shows \(g\mid X-1\). When \(4\mid j\), three factors meeting at 1 would force \(4\mid H'_j(1)=3j+2\). For \(j=2d\) the binary root at 1 already has multiplicity two. The odd case uses the earlier binary count directly. [Second-order divisibility](CunninghamJonesDyadicSecondOrder.lean) · [Separation and derivative obstruction](CunninghamJonesWildResidueSeparation.lean) · [Fiber count](CunninghamJonesWildFactorFibers.lean)

A typical odd \(d\) has an order certificate that bounds the binary count by the number of divisors of \(d\) times \(\varphi(d)/\mathrm{ord}_d(2)\). The resulting height bound works for every \(2^h d\). If \(E_X\) contains the exceptional odd parts up to \(X\), the number of uncovered positive degrees through \(X\) is at most \(K|E_X|+\lfloor X/2^K\rfloor\) for every \(K\). First take \(X\) large at fixed \(K\), then take \(K\) large. [Order certificate](CunninghamJonesIntrinsicDegreeCost.lean) · [Cost of a dyadic tower](CunninghamJonesWildTowerCost.lean) · [Density transfer](CunninghamJonesDyadicDegreeDensity.lean)

An independent finite calculation enumerated monic positive-degree factorizations modulo 4 of the monic normalization \(X^{j+1}+X+2\) for \(1\le j\le32\). For each binary split it solved the coefficient equations for every lift modulo 4, then recursively maximized the number of factors. The maximum was \(1+\Omega(X^d-1)\) for odd \(j\) and \(2+\Omega(X^d-1)\) for even \(j\) throughout this range. The Lean theorem over \(\mathbb Q_2\) proves an upper bound.

Lean 4.33.1 independently rebuilt and kernel-replayed 86 notebook modules. The 282 recursively resolved Formal Conjectures sources matched the pinned revision. The replay recorded 231 axiom reports covering all 59 named comparisons. Two reports were axiom-free. The others used only `propext`, `Classical.choice` and `Quot.sound`. The comparison imported both canonical chain declarations and the earlier odd-degree theorem alongside the all-degree result.

The live Cunningham declarations matched the pinned source. The DeepMind issue and statement pull requests concern prime chains. Searches of Open Math Agents for the paper and the even-degree formulation returned no matching result. Left to Solve listed 29,368 records, with three Cunningham OEIS entries and three nested chain statements. The closest personal result counted odd degrees and used a binary squarefree reduction. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Statement pull request](https://github.com/google-deepmind/formal-conjectures/pull/4770) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind) · [Odd-degree near-square result](https://github.com/vincentkoc/solved-conjectures/pull/1028)

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" CunninghamJonesAllDegreeWindow)
~~~

Codex assisted with the formalization.