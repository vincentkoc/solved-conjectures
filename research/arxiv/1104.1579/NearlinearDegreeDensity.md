# Density-one odd degrees for a near-linear logarithmic window

For odd \(t\ge3\) put \(L_t=\lfloor\log_2 t\rfloor\) and \(P_{t,j}(x)=2(2^t+1)/3+x+\cdots+x^j\). Suppose \(J\colon\mathbb N\to\mathbb N\) satisfies, for every positive integer \(k\), \(J(L)^k\le L^{k+1}\) for all sufficiently large \(L\). There is a fixed set \(G\) of relative natural density one among odd degrees and a set of relative natural density one among odd parameters \(t\ge3\) such that
\[
  P_{t,j}\text{ is irreducible over }\mathbb Q
  \qquad(j\in G,\ j\le J(L_t)).
\]
The sets can depend on \(J\). The parameter set works simultaneously for all eligible degrees at each parameter. The cutoff may oscillate and includes \(J(L)=\lfloor L\,2^{\sqrt{\log_2 L}}\rfloor\). [Theorem](CunninghamJonesNearlinearDegreeDensity.lean) · [Jones, Conjecture 4.1](https://arxiv.org/pdf/1104.1579#page=7)

The earlier positive-density composite-degree result covers powers \(L^s\) with fixed \(s<2\) on a selected subset. This result gives full density among odd degrees throughout every \(L^{1+o(1)}\) window. It leaves open both the full polynomial exception list and the integer prime-seed conjectures. [Composite degrees](CompositeJonesDegreeDensity.md) · [Pinned chain declarations](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean)

## Large-order divisors

For a growing nondecreasing integer \(h(n)=o(n)\), almost every degree \(j\) has a prime divisor \(q\) with both \(q\) and \(\operatorname{ord}_q(2)\) at least \(D=2^{h(\lfloor\log_2j\rfloor)}\). At height \(X\), take \(n=\lfloor\log_2X\rfloor\) and \(h=h(n)\). There are two ways an integer above \(2^{\lfloor n/2\rfloor}\) can lack a witness. Its prime factors may all be at most \(Y=2^{3h}\). Otherwise it is divisible by a prime above \(Y\) of order below \(2^h\). The short-order primes divide a product of Mersenne numbers, and their multiples account for at most \(X/2^h\) integers. [Short orders](CunninghamJonesShortFactorMultiples.lean) · [Density estimate](CunninghamJonesTypicalDivisorDensity.lean)

For small-prime-supported integers, let \(S\subseteq[2^b,X]\) have no prime factors above \(Y=2^y\). For every prime \(p\le Y\), the valuations of factorials satisfy \(Yv_p(X!)\le4Xv_p(Y!)\). Thus \((\prod_{j\in S}j)^Y\) divides \((Y!)^{4X}\), and \(b\,\#S\le4Xy\). This gives the smooth-degree estimate without a smooth-number asymptotic. [Factorial comparison](CunninghamJonesSmoothFactorialComparison.lean) · [Finite count](CunninghamJonesSmoothDegreePopulation.lean)

For a witnessed odd degree, write \(j=mq\). The number of local cyclotomic factors is at most \(1+m+j/\operatorname{ord}_q(2)\), hence at most \(1+2j/D\). The resulting height fits the simultaneous Jones irreducibility budget. A monotone dyadic maximum absorbs arbitrary oscillations of \(J\). [Local factors](CunninghamJonesTypicalDivisorCost.lean) · [Envelope](CunninghamJonesSubpowerEnvelope.lean) · [Cutoff comparison](CunninghamJonesCutoffExcess.lean)

Through degree 100,000, exactly 49,454 of the 49,999 odd degrees starting at 3 have a witness for \(h(n)=\lfloor\sqrt n\rfloor\). Direct multiplicative orders and cyclotomic factor counts verified the bound at every witnessed degree. Integer factorials verified the product divisibility for all 150 cutoffs \(1\le Y\le X\) at \(X=10,20,30,40,50\).

Lean 4.33.1 rebuilt and independently kernel-replayed all 63 notebook modules. The audit checked 170 axiom reports, including all 40 selected declarations. Three reports were axiom-free. The other reports used only `propext`, `Classical.choice` and `Quot.sound`. All 282 recursively resolved Formal Conjectures sources matched the pinned revision.

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" CunninghamJonesNearlinearDegreeDensity)
~~~

Codex assisted with the formalization.
