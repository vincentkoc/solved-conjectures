# Prime-power degrees for every smooth Jones coefficient

Fix a natural bound $B$. A set of rational primes $q$ of **relative natural density one** has the following simultaneous property. For every $n\ge0$ and every $m\ge2$ whose prime factors are at most $B$, the polynomial $m+X+\cdots+X^{q^n}$ is irreducible over $\mathbb Q$. Both the coefficient and all its prime exponents can vary after $q$ has been chosen. The ordinary density counts primes through $X$ and divides by $\pi(X)$. [Unconditional density declarations](CunninghamJonesSmoothNaturalDensity.lean.in) · [Polynomial implication](CunninghamJonesSmoothPrimePowers.lean)

The arithmetic statement is stronger than the single common divisor needed by the polynomial proof. For any finite set $A$ of rational primes, cutoff $B$ and prescribed number $r$, almost every prime $q$ admits at least $r$ distinct primes $\ell>B$ dividing $q-1$ and every $\operatorname{ord}_q(a)$ for $a\in A$. The order assertion applies away from primes in $A$, a finite set. [Common-order theorem](CunninghamJonesCommonPrimeDensity.lean)

There are also mixed degrees. Fix a prime $\ell>B$ and let $A$ be the primes at most $B$. Take the class of primes $q$ for which $\ell$ divides $q-1$ and every $\operatorname{ord}_q(a)$ for $a\in A$. Its lower relative prime density is at least $(1-|A|/\ell)/(\ell-1)$. Every positive degree $j$ supported on this class gives an irreducible Jones polynomial for every such $m$, with unrestricted multiplicities on both sides. [Lower bound and mixed degrees](CunninghamJonesMixedPrimeBases.lean)

## Why the common primes exist

Use a finite set $S$ of test primes $\ell>T$. Let $Z(q)$ count the members of $S$ dividing $q-1$. Each such progression has mean $w_\ell=1/(\ell-1)$. Distinct progression events are pairwise independent because the joint modulus is their product and Euler's totient is multiplicative. With $\mu=\sum_{\ell\in S}w_\ell$, the variance of $Z$ tends to $\sum_{\ell\in S}(w_\ell-w_\ell^2)\le\mu$. The divergence of the sum of prime reciprocals allows $\mu$ to be arbitrarily large for every fixed $T$. [Finite moments and divergence](CunninghamJonesOrderMoments.lean) · [Cyclotomic splitting means](../../erdos/478/Erdos478GapPatternMeans.lean)

Suppose $\ell\mid q-1$ but $\ell$ misses the order of a generator $a$ modulo $q$. For $q\nmid a$, the order divides $(q-1)/\ell$. Consequently $X^\ell-a$ divides $X^{q-1}-1$ over the prime field and splits completely. If $q\mid a$, the reduced polynomial is $X^\ell$. Over $\mathbb Q$, the radical polynomial is irreducible because the prime $a$ cannot be an $\ell$th power of a rational number. Its splitting field also splits the $\ell$th cyclotomic polynomial. Both irreducible degrees $\ell$ and $\ell-1$ divide the field degree, so their product does too. The complete-splitting density is therefore at most $1/[\ell(\ell-1)]$. The pinned Artin development also gives a local equivalence for radical splitting away from the exceptional primes. [Radical field and local proof](CunninghamJonesPrimeRadicals.lean) · [Prior radical splitting criterion](https://github.com/KitaKen1/simultaneous-primitive-roots/blob/bb3b4fff6bb0210a0f94fc535bf9adbf46ecc55a/lean/SimultaneousPrimitiveRoots/Artin/RadicalField.lean)

Let $F(q)$ count all split radicals for $(\ell,a)\in S\times A$. Its mean is at most $\mu |A|/T$. A progression hit which fails one generator contributes at least one to $F$. If fewer than $r$ tests succeed and $\mu\ge4r$, either $Z\le\mu/2$ or $F\ge\mu/4$. The variance estimate and the bound on the mean of $F$ give exceptional upper density at most $4/\mu+4|A|/T$. Choosing $T$ and then $S$ makes this arbitrarily small. Only fixed finite families of fields occur in each limit. [Splitting count](CunninghamJonesOrderSplitting.lean) · [Limiting argument](CunninghamJonesCommonPrimeDensity.lean)

For coprime coefficient and degree, the Jones criterion gives irreducibility if some common divisor of the orders of all coefficient primes modulo all degree primes fails to divide the degree. Choose $\ell>B$ and $\ell\mid q-1$. Then $q>B$, so $q\nmid m$, and $\ell\nmid q^n$. The criterion applies simultaneously to all $m,n$. The same argument works when every prime factor of a mixed degree belongs to a single common-order class. [Factor-degree criterion](CunninghamJonesCommonOrder.lean)

## Scope and sources

Jones's Conjecture 4.1 asks for an exact reducibility classification at specified coefficients and degrees. The two pinned DeepMind declarations concern infinitely many prime seeds for the integer recurrences $2p+1$ and $2p-1$ with exact termination at each positive length. Those questions remain open. [Jones, §4](https://arxiv.org/pdf/1104.1579#page=7) · [Pinned DeepMind predicates and hypotheses](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean)

For each fixed coefficient the notebook already proves irreducibility in every sufficiently large degree. It also proves uniform integer-degree density one for smooth coefficients with up to three prime divisors, and the corresponding unrestricted result assuming a fixed-support $p$-adic logarithm bound. The prime-base theorem here allows an arbitrary finite support with unbounded coefficient exponents and supplies its analytic input unconditionally. [Eventual irreducibility](JonesLargeDegree.md) · [Earlier smooth-coefficient density](SmoothCoefficientDegrees.md) · [Earlier finite prime-base certificates](JonesCommonOrderDegrees.md)

Among the 148,928 primes $11<q\le2{,}000{,}000$, 148,846 have a nontrivial common divisor of the orders of $2,3,5,7,11$. The stronger test that none of these generators is an $\ell$th power for some $\ell\mid q-1$ succeeds for 148,219 primes. Restricting to $\ell>11$ leaves 147,193. These are counts of sufficient witnesses. The other bases may also give irreducible polynomials.

The core uses `CunninghamChain.JonesSmoothOrders`. The ordinary specialization supplies the degree-one prime ideal theorem from the pinned Tau Ceti port. The pins are Lean 4.33.1, mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and Formal Conjectures `f606af160664c5a10952e9a957b100a1cd45bbeb`. [Pinned analytic source](https://github.com/KitaKen1/simultaneous-primitive-roots/tree/bb3b4fff6bb0210a0f94fc535bf9adbf46ecc55a/lean) · [Adapter and independent analytic replay](../../erdos/478/FactorialDeficitDensity.md)

A clean build and independent kernel replay covered all 43 notebook modules in the dependency closure, including the ordinary prime ideal theorem adapter. The 282 transitive Formal Conjectures sources matched the pin. All 20 printed declarations use only `propext`, `Classical.choice` and `Quot.sound`. The live DeepMind issue and merged PR formalize the two integer-chain questions. Searches of DeepMind, Open Math Agents and 15,332 Left to Solve records found the three existing integer-chain reductions and no matching prime-base density formalization. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/4770)

For the core, replay `CunninghamJonesMixedPrimeBases`. For the ordinary specialization, set `FC` to the pinned Formal Conjectures checkout and `PORT_LEAN` to the pinned port's `lean` directory. From the notebook root run the following commands. [Notebook replay](../../README.md#replay)

```sh
(cd "$PORT_LEAN" && lake build TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PrimeIdealTheorem \
  TauCeti.NumberTheory.ArithmeticDirichletSeries.ResidueDegree.NaturalDensity)
snapshot=$(mktemp -d)
git archive HEAD scripts/replay-research research | tar -x -C "$snapshot"
for input in "$snapshot/research/erdos/478/Erdos478NaturalDensity.lean" \
  "$snapshot/research/arxiv/1104.1579/CunninghamJonesSmoothNaturalDensity.lean"; do
  cp "$input.in" "$input"
done
(cd "$FC" && lake env sh -ec '
  export LEAN_PATH="$1/.lake/build/lib/lean:$LEAN_PATH"
  export LEAN_SRC_PATH="$1/vendor:$1:$LEAN_SRC_PATH"
  python3 "$2/scripts/replay-research" CunninghamJonesSmoothNaturalDensity
' sh "$PORT_LEAN" "$snapshot")
```

Codex assisted with the Lean proofs. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/4770) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents/issues?q=Cunningham) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind)
