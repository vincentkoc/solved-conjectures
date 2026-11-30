# Composite Jones degrees below powers of the logarithm

For odd \(t\ge3\) set \(P_{t,j}(x)=2(2^t+1)/3+\sum_{i=1}^j x^i\). For each real \(0<s<2\) there is a fixed set \(G\) of odd composite degrees with positive lower natural density among **all** positive integers. For a set of relative natural density one among odd \(t\ge3\), the polynomial \(P_{t,j}\) is irreducible over \(\mathbb Q\) simultaneously for every \(j\in G\) with \(j\le\lfloor\log_2t\rfloor^s\). [Main theorem](CunninghamJonesCompositePowerWindow.lean) · [Earlier prime-degree result](SubsquarePrimeDegrees.md)

Choose a positive integer \(k>4s/(2-s)\), and set \(L(q)=1+\lfloor q^{1/k}\rfloor\). Take \(G\) to consist of the products \(j=mq\) with odd \(m>1\), \(m^k\le q\), and odd prime \(q\) satisfying \(q\le (L(q)\operatorname{ord}_q(2))^2\). For all sufficiently large \(X\),
\[
 X \le 131072k\,\#\{j\in G:j\le X\}.
\]
This density is measured in the ordinary integers. The earlier full-relative-density prime-degree theorem applies to primes, which themselves have ordinary density zero. The present theorem leaves the full Jones exception list and the two canonical integer prime-chain infinitude conjectures open. [Composite set](CunninghamJonesCompositeDegreeBlocks.lean) · [Counting theorem](CunninghamJonesCompositeDegreeCounts.lean) · [Jones, Conjecture 4.1](https://arxiv.org/pdf/1104.1579#page=7) · [Pinned integer-chain conjectures](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean)

## Counting the degrees

The sufficient order condition has relative density one among primes. At \(X=4^{4n}\), group the odd cofactors into intervals below \(4^{i+1}\) for \(i<n/k\). Pair each cofactor with a qualifying prime \(4^{2n}<q\le4^{4n-i-1}\). Each product is at most \(X\), and the prime exceeds the square root of \(X\), so these representations cannot overlap between blocks. A uniform lower bound for the primes in each band leaves a positive fraction after summing over the \(i\). Interpolation between consecutive powers gives the stated bound for every sufficiently large \(X\). [Prime bands](CunninghamJonesCompositePrimeBands.lean) · [Disjoint products](CunninghamJonesCompositeDegreeCounts.lean)

## Controlling reducible specializations

In degree \(j=mq\), reduction modulo 2 bounds the number of irreducible factors of the limiting 2-adic polynomial by \(1+m+\lfloor j/\operatorname{ord}_q(2)\rfloor\). The cyclotomic layers whose index is divisible by \(q\) have irreducible factors of degree at least \(\operatorname{ord}_q(2)\). The remaining indices divide \(m\), and their totients sum to at most \(m\). The order condition gives a bound \(12j^{1/2+2/k}\) for the local factor count plus \(\lfloor\sqrt j\rfloor+2\). Since \(s(1/2+2/k)<1\), the 2-adic counting estimate makes the total exceptional proportion tend to zero in the stated window. [Cyclotomic layers](CunninghamJonesLargeDivisorLayers.lean) · [Power estimate](CunninghamJonesCompositeCosts.lean) · [Density of admissible parameters](CunninghamJonesUniversalLayerWindow.lean)

At \(X=10^6\), direct enumeration counted 172,571, 82,090 and 27,802 eligible composite degrees for \(k=2,4,8\) respectively. For the eligible degrees through 10,000 the finite-field factor count, computed from the cyclotomic order formula, satisfied the large-divisor bound in all 2,145 checks across these three choices.

Lean 4.33.1 rebuilt the 52-module notebook dependency closure in a fresh output directory. Independent kernel replay passed for all 52 modules. The 163 axiom reports included all 50 selected declarations. Two reports were axiom-free, and every other report used only `propext`, `Classical.choice` and `Quot.sound`. All 282 recursively resolved Formal Conjectures source files matched revision `f606af160664c5a10952e9a957b100a1cd45bbeb`.

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" CunninghamJonesCompositePowerWindow)
~~~

Codex assisted with the formalization.
