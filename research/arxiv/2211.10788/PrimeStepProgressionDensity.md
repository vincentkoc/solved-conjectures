# Simultaneous irreducibility of prime-step Hosoya forms

Let \(U_n=F_n+L_{n+1}=2F_n+F_{n+2}\). For an odd prime \(q\) and a nonempty finite set \(R\) of natural offsets, let \(k\) be the number of distinct residues of \(R\) modulo \(q\). The rational primes \(p\) for which **every** upper index polynomial \(P_{r,q}\), \(r\in R\), is irreducible modulo \(p\), and which divide **no** \(U_{r+qj}\) with \(r\in R\) and \(j\ge0\), have relative natural density
\[
  \frac{q+1-k}{q^2}.
\]
Here \(P_{r,q}(X)=H_{r,q}(X,1)\), where \(H_{r,q}(F_j,F_{j+1})=U_{r+q(j+1)}\). All irreducible reductions outside a finite set of primes already satisfy the nondivisibility condition. Other primes can miss the progressions as well. For \(q=3\), one offset gives density \(1/3\), two distinct residues give \(2/9\), and all three give \(1/9\). [Density theorem](HosoyaProgressionOrdinaryRootLaw.lean.in) · [Primes dividing progression values](HosoyaProgressionDivisorObstruction.lean) · [Canonical prime-values question](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean)

For every fixed positive odd step \(d\), including composite steps, the joint distribution of the **projective root counts** at any finite collection of offsets is the following finite distribution. Choose \(a\) uniformly among the units modulo \(d\), and \(s,t\) independently and uniformly modulo \(d\). At offset \(r\), count the solutions \(i\bmod d\) of
\[
    ai+rs-t=i.
\]
Use the same triple for every offset. Every real-valued function of these counts has the stated limiting mean over primes. The earlier projective and factor-degree formulas compute at a prescribed prime. The earlier Dickson root law gives the affine action on the two underlying radical coordinates. This result identifies the simultaneous action on the actual progression polynomials. [Root-count transfer](HosoyaProgressionFixedCounts.lean) · [Earlier local counts](ProjectiveRootCounts.md) · [Earlier Dickson law](OddLevelRootDensities.md)

Write \(\alpha=(1+\sqrt5)/2\), \(\beta=1-\alpha\), \(A=\beta/\alpha\), and \(B=(3+\alpha)/(3+\beta)\). Choose \(u^d=A\), \(v^d=B\), and a primitive \(d\)th root of unity \(z\). At offset \(r\) the root indexed by \(i\) has \((x+\alpha)/(x+\beta)=u^r z^i/v\). The ratio cannot equal one in characteristic zero because \((\alpha-\beta)U_r\ne0\). The fractional linear map gives all \(d\) distinct roots. An automorphism with parameters \((a,s,t)\) sends \(i\) to \(ai+rs-t\), including when it interchanges \(\alpha,\beta\). Scaling roots by the leading coefficient gives a monic integral model without changing prime root counts away from the primes dividing \(U_r\). [Root coordinates](HosoyaProgressionRootCoordinates.lean) · [Galois action](HosoyaProgressionRootAction.lean) · [Integral model](HosoyaProgressionRootModels.lean)

For prime \(d=q\), a missing root forces \(a=1\). If \(s=0\), the \(q-1\) nonzero \(t\) avoid all the offsets. Each of the \(q-1\) nonzero choices of \(s\) forbids exactly \(k\) choices of \(t\). Dividing the resulting count by \(q^2(q-1)\) gives the formula. Away from leading coefficient primes, the prime-step irreducibility criterion equates missing projective roots with irreducible reduction. Consecutive Fibonacci numbers are coprime, so a prime dividing a progression term would supply a projective root, including at infinity. [Finite group count](HosoyaProgressionPrimeProfiles.lean) · [Prime-step criterion](HosoyaFactorDegreeDescent.lean)

Independent evaluation of the binary forms counted 3,950 projective fibres across 790 step–prime pairs, with \(q=3,5,7\) and \(p\le1700\) away from \(5,11,q\). For each pair the root counts followed one of the four predicted patterns: one root at every offset, full fibres at every offset, empty fibres at every offset, or a full fibre at one offset and empty fibres at the others. Testing the first \(2p+2\) terms also placed every actual divisibility hit in a nonempty fibre. The infinitude of primes equal to a whole \(U_n\) remains open. [Ching et al.](https://arxiv.org/abs/2211.10788) · [Moree and Stevenhagen](https://arxiv.org/abs/math/9912253) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Canonical statement PR](https://github.com/google-deepmind/formal-conjectures/pull/8156)

Lean 4.33.1 independently rebuilt and kernel-replayed 89 notebook modules. The comparison checked the exact canonical prime-values statement, the consecutive-Fibonacci specialization and the simultaneous density with its prime-counting denominator. The audit covered 47 named declarations and 334 axiom reports. One was axiom-free, and the others used only `propext`, `Classical.choice` and `Quot.sound`. All 282 recursively resolved Formal Conjectures sources matched the pin. The 197 external TauCeti dependencies matched their source and object receipts.

## Replay

Use the [pinned TauCeti port](GlobalRankDivisorDensity.md#verification-and-replay) at revision `bb3b4fff6bb0210a0f94fc535bf9adbf46ecc55a`. Set `FC` to the pinned Formal Conjectures checkout and `PORT_LEAN` to the port. From the notebook, run

~~~sh
(cd "$PORT_LEAN" && lake build \
  TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PrimeIdealTheorem \
  TauCeti.NumberTheory.ArithmeticDirichletSeries.ResidueDegree.NaturalDensity)
snapshot=$(mktemp -d)
git archive HEAD scripts/replay-research research | tar -x -C "$snapshot"
topic="$snapshot/research/arxiv/2211.10788"
adapter="$snapshot/research/erdos/478/Erdos478NaturalDensity.lean"
cp "$adapter.in" "$adapter"
cp "$topic/HosoyaProgressionOrdinaryRootLaw.lean.in" "$topic/HosoyaProgressionOrdinaryRootLaw.lean"
(cd "$FC" && lake env sh -ec '
  export LEAN_PATH="$1/.lake/build/lib/lean:$LEAN_PATH"
  export LEAN_SRC_PATH="$1/vendor:$1/ported:$1:$LEAN_SRC_PATH"
  python3 "$2/scripts/replay-research" HosoyaProgressionOrdinaryRootLaw
' sh "$PORT_LEAN" "$snapshot")
~~~

Codex assisted with the formalization.
