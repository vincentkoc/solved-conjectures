# Fixed divisor for two Cunningham prefixes with an offset

Let \(A_i(x)\) and \(B_i(x)\) denote the canonical first- and second-kind terms, starting at \(x\) and iterating \(y\mapsto2y+1\) and \(y\mapsto2y-1\), respectively. For \(h,k\ge0\), put
\[
P_{h,k}(x)=\prod_{0\le i<k}A_i(x+h)B_i(x).
\]
The theorem computes the greatest common divisor \(D_{h,k}\) of \(P_{h,k}(p)\) over all prime bases \(p>b\), for every threshold \(b\). Every positive integer base gives a multiple of \(D_{h,k}\). For any finite set of primes, infinitely many prime bases attain the minimum at all of them simultaneously. Setting \(h=0\) recovers the earlier common-seed divisor by equality in Lean. [Fixed divisor and prime-base witnesses](CunninghamOffsetFixedDivisor.lean) · [Canonical terms and exact-length conjectures](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean) · [Common-seed calculation](https://github.com/vincentkoc/solved-conjectures/pull/788)

## The exponent at \(q\)

Only primes \(q\le2k\) can contribute. An empty prefix has divisor one. For \(k>0\), the exponent at 2 is one if \(h\) is odd and zero otherwise. At an odd prime the exponent vanishes if \(2\) fails to generate the units modulo \(q\), or if \(q\mid h+2\). In the remaining cases write \(d=q-1\) and find the least \(0\le j<d\) with \(h+2\equiv2^{j+1}\pmod q\). [Local formula](CunninghamOffsetLocalExponent.lean) · [Support bound](CunninghamOffsetCoverBound.lean) · [Parity](CunninghamOffsetParity.lean)

* If \(k\ge d\), put \(m=\lfloor(k+j)/d\rfloor\). The exponent is \(m+v_q(m!)\) when \(2^{q-1}\not\equiv1\pmod{q^2}\), and \(m\) in the exceptional lift where the order of two stays \(q-1\) modulo \(q^2\). [Full-period minimum](CunninghamOffsetLongMinimum.lean) · [Prime-square order dichotomy](CunninghamPairedWieferichLevels.lean)
* If \(k<d\), test the residues \(a\ne0\bmod q\). The exponent is zero if some \(a\) satisfies \(2^i(a+h+1)\ne1\) and \(2^i(1-a)\ne1\bmod q\) for every \(0\le i<k\). It is one otherwise. At \(h=1,k=3,q=5\) the two forbidden sets are \(\{1,2,4\}\) and \(\{0,2,3\}\). They already cover the field before the first full period. [Short-prefix minimum](CunninghamOffsetShortMinimum.lean)

## Proof

The multiplicative coordinates of the two branches are \(a=x+h+1\) and \(b=1-x\), whose sum is \(h+2\). At a primitive odd prime, a nonzero coordinate is \(2^{u+1}\bmod q\) for some \(u<d\). At each prime-power level one can lift that phase to a base \(y\equiv1\bmod q\). The first \(u\) factors at \(y\) and its entire lower branch are units. Removing them transfers divisibility of the original length-\(k\) branch to the unshifted length-\(k+u\) product. [Phase transfer](CunninghamOffsetPhaseTransfer.lean) · [Lifting and lower bound](CunninghamOffsetPhaseLower.lean)

With just one active coordinate its phase must be \(j\). A suitable lift at \(x\equiv1\bmod q\) attains the corresponding minimum. With two active coordinates the two unshifted length-\(k\) bounds suffice once \(k\ge d\). The factorial comparison uses \(v_q(m+1)<m\) for \(m\ge1\). Before the first period, the lifted minimum is at most one and the finite residue cover decides whether a factor is forced. [Minimizing lift](CunninghamOffsetMinimizer.lean) · [Two active coordinates](CunninghamOffsetBlockBounds.lean) · [Nonprimitive case](CunninghamOffsetAvoidance.lean)

The prime-base greatest common divisor concerns products of canonical terms. The shifted start \(p+h\) has no primality assumption. Infinitude of prime prefixes and exact positive lengths remains open. General fixed divisors over subsets have a classical theory. [Bhargava on fixed divisors](https://www.sciencedirect.com/science/article/pii/S0022314X9892220X) · [Jones](https://arxiv.org/abs/1104.1579)

An independent valuation calculation matched all 7,524 cases tested, including 259 positive valuations before a full period. The check used offsets 0 through 17 and primes through 37.

Lean 4.33.1 rebuilt and independently kernel-replayed 25 notebook modules, including an audit of 58 named declarations. All 113 axiom reports used at most `propext`, `Classical.choice` and `Quot.sound`. Two reports were axiom-free. All 285 recursively compiler-resolved Formal Conjectures sources matched the pinned revision, including the top-level imports.

The live DeepMind source matched the pinned integer-chain declarations. The related Open Math Agents work and the three Cunningham entries among 26,729 Left to Solve records concern reductions of the infinitude conjectures. Targeted searches for the offset fixed divisor and its local exponents returned no matching result there. The earlier common-seed fixed divisor is the specialization at zero offset. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/4770) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind) · [Common-seed calculation](https://github.com/vincentkoc/solved-conjectures/pull/788)

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" CunninghamOffsetFixedDivisor)
~~~

Codex assisted with the formalization.