# The fixed divisor of two Cunningham prefixes from the same seed

For a positive seed $x$, multiply the first $k$ terms of each Cunningham chain starting at $x$. Call the product $P_k(x)$. The initial term occurs twice, once on each side. For every lower bound $b$, the greatest common divisor of $P_k(p)$ over all primes $p>b$ is the same integer $D_k$. Its prime exponents are as follows. [Product and hit counts](CunninghamPairedDivisorLevels.lean) · [Fixed divisor theorem](CunninghamPairedFixedDivisor.lean)

- The exponent is zero at 2 and at any odd prime $q$ for which 2 is not a primitive root modulo $q$.
- At an odd primitive-root prime put $m=\lfloor k/(q-1)\rfloor$. If $2^{q-1}\equiv1\bmod q^2$, the exponent is $m$. Otherwise it is $m+v_q(m!)$.

Only primes $q\le k+1$ can contribute. For example, $D_2=3$, $D_5=45$ and $D_{10}=200475$. The minima at any finite set of primes occur simultaneously for infinitely many prime seeds. Equivalently, for every cutoff $B$, infinitely many prime $p$ have $\gcd(P_k(p)/D_k,B!)=1$. The result describes forced divisibility in the product. Jones asks for prime terms at every prefix position on one chosen side and a composite at the next term. Those infinitude questions remain open. [Prime-seed simultaneous minima](CunninghamPairedDivisorPrimeSeeds.lean) · [Canonical predicates](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean) · [Jones](https://arxiv.org/abs/1104.1579)

## Local multiplicities

If 2 generates the units modulo $q^e$, one of $x+1$ and $1-x$ is a unit, and each complete block of $\varphi(q^e)$ steps has a hit on its side. For the seed 1, the lower orbit is identically 1 and the upper value at position $i$ is $2^{i+1}-1$. The seed therefore realizes exactly $\lfloor k/\varphi(q^e)\rfloor$ hits whenever the order is maximal. A maximal order modulo $q^2$ lifts through all higher powers. Summing the hit counts gives the factorial correction by Legendre's formula. [Forced hits](CunninghamPairedForcedLevels.lean) · [Valuation sum](CunninghamPairedProductValuations.lean) · [Prime-power lift](CunninghamJonesDyadicOrderLift.lean) · [Factorial term](CunninghamPairedFactorialDivisor.lean)

At a primitive-root prime with $2^{q-1}\equiv1\bmod q^2$, take $x=q+1$. It has the same hits as 1 modulo $q$ and no hits on either side modulo $q^2$. At a nonprimitive odd prime, the two orbits exclude at most $2\operatorname{ord}_q(2)<q$ residues in total. A remaining seed residue is a unit. The Chinese remainder theorem combines these local minimizers modulo $q^{v_q(D_k)+1}$, and Dirichlet supplies infinitely many prime seeds in the resulting class. [Exceptional lifts](CunninghamPairedWieferichLevels.lean) · [Local minimizers](CunninghamPairedExceptionalDivisor.lean) · [Exponent formula](CunninghamPairedLocalExponent.lean)

Stones proves a primitive-root obstruction for a single prime chain of length $q-1$. Here the product runs over both integer prefixes, and each divisor is counted with its multiplicity. [Stones, *On prime chains*](https://arxiv.org/abs/0908.2166)

The earlier gap criterion decides whether a pair can avoid *all* small factors, for independent lengths and a seed offset. The present theorem fixes the offset to zero and the two lengths to $k$, and computes the multiplicity of every unavoidable prime. [Paired local criterion](PairedRoughStops.md)

## Verification

Independent integer arithmetic compared the formula with the exact gcd over all 184 prime seeds through 1,100 at each length from one through 120. Separate modular checks at the base-two Wieferich primes 1,093 and 3,511 verified that the seed $q+1$ has no hit modulo $q^2$ over two full periods modulo $q$. Neither example assumes that 2 is primitive there.

Lean 4.33.1 rebuilt 12 proof modules and a separate audit module from frozen sources. All 13 passed independent kernel replay. The 64 axiom reports covered all 35 named declarations and used only `propext`, `Classical.choice` and `Quot.sound`. All 285 compiler-resolved Formal Conjectures sources matched `f606af160664c5a10952e9a957b100a1cd45bbeb`, with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

The pinned and live DeepMind target matched at blob `8382591fd9ff1deabdb3cede17fc00dfcb2e73e3`. The three Left to Solve entries among 24,863 solved records were reductions of the canonical one-sided conjectures. Open Math Agents returned the corresponding reduction threads and an unrelated OEIS statement. The [earlier paired-prefix theorem](https://github.com/vincentkoc/solved-conjectures/pull/436) tests whether every small factor can be avoided at an offset. Here the fixed divisor records the minimum valuation of each unavoidable factor. Searches for the fixed divisor, Wieferich primes, factorial terms and simultaneous valuation minima found no matching formula in the checked repositories. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Canonical formalization](https://github.com/google-deepmind/formal-conjectures/pull/4770)

To replay from the notebook root under the pinned environment, run

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" CunninghamPairedFixedDivisor)
~~~

Codex assisted with the formalization.
