# Equal totients inside the same interval

Fix real $a,c\ge0$ and let $I=(A,A+H]\cap\mathbb N$. Count an input $n\in I$ as exceptional when fewer than $(\log H)^a$ **other** inputs $m\in I$ satisfy $\varphi(m)=\varphi(n)$. For some $B=B(a,c)>0$ and all sufficiently large integers $H$,
\[
\#\{n\text{ exceptional}\}\,\log\log H\le BH
\qquad(0\le A\le H(\log H)^c).
\]
The same constant and threshold work for every allowed translate. Thus the exceptional fraction tends to zero uniformly. Taking $a=0$ gives the same upper bound for failures of the pinned predicate `CarmichaelTotientFor`. Whether that predicate holds for every positive integer remains open. [Uniform count](CarmichaelTotientIntervalMultiplicity.lean) · [Relative frequencies and original failures](CarmichaelTotientOriginalFrequency.lean) · [Pinned conjecture](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/CarmichaelTotient.lean)

Luca and Pollack’s Theorem 1.1 gives substantially larger lower bounds for the multiplicity of $\varphi(n)$ for almost every input when the other preimages range over all natural numbers. Here both inputs belong to the same prescribed interval, and the exceptional fraction has a bound uniform over its location in the stated range. The argument below uses the classical lower Mertens estimate in fixed reduced progressions. [Luca and Pollack, *An arithmetic function arising from Carmichael’s conjecture*](https://www.numdam.org/article/JTNB_2011__23_3_697_0.pdf) · [Progression estimate in Lean](../feit-thompson-primes/FeitThompsonProgressionMertens.lean)

## How the interval restriction enters

For an arbitrary positive modulus $D$, a totient divisible by $D$ takes at most $\lfloor(A+H)/D\rfloor$ distinct values on $I$. Each value having fewer than $K$ preimages in $I$ accounts for at most $K$ exceptional inputs. It remains to control the inputs for which $D\nmid\varphi(n)$. [Counting fibers](CarmichaelTotientLocalCounts.lean)

For a finite set $S$ of primes, write $h(n)=\#\{q\in S:q\mid n\}$ and $M=\sum_{q\in S}1/q$. A divisibility count in a translated interval differs from $H/d$ by at most one. For distinct primes the product of the two divisibility indicators is the indicator of divisibility by their product. Expanding the square gives
\[
\sum_{n\in I}(h(n)-M)^2\le HM+3|S|^2
\]
for every translate. If each $q\in S$ is $1\pmod p$, Euler’s product for the totient gives $p^{h(n)}\mid\varphi(n)$. [Translated second moment](CarmichaelTotientPrimeFactorVariance.lean) · [Prime-power divisibility](CarmichaelTotientValuationDivisors.lean)

Take $z=\lfloor H^{1/16}\rfloor$ and the primes $q\le z$ that are $1\pmod p$. For every fixed prime $p$, their reciprocal mass is eventually at least both $1$ and $\log\log H/(2p)$. The second moment gives an upper bound of $104pH/\log\log H$ for inputs missing $p^{\lfloor\log\log H/(4p)\rfloor}$ from their totient. The constants are uniform in $A$. [Progression mass](CarmichaelTotientProgressionMass.lean) · [Prime-power losses](CarmichaelTotientPrimePowerDensity.lean)

Divergence of the prime reciprocal sum supplies a fixed finite set $T$ with $\sum_{p\in T}\log(p)/(4p)>a+c+1$. Enlarging this sum absorbs the bounded loss from the floors. The product of the selected prime powers therefore exceeds $(\log H)^{a+c+1}$ eventually. Summing the finitely many prime-power exceptions and applying the fiber count with $K=\lceil(\log H)^a\rceil+1$ proves the result. [Common modulus](CarmichaelTotientAggregateModulus.lean)

## Replay

An independent Lean 4.33.1 build and kernel replay checked all 17 modules against the pinned Formal Conjectures source and six signed notebook prerequisites. The 38 named axiom reports, including all 26 local reports, used only `propext`, `Classical.choice` and `Quot.sound`. From the notebook root set `runner="$PWD/scripts/replay-research"`. With `FC` pointing to the pinned checkout, run:

```sh
(cd "$FC" && lake env python3 "$runner" CarmichaelTotientOriginalFrequency)
```
