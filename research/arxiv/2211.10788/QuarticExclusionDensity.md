# Three divisor tests on the Hosoya diagonals

Among all rational primes, the exact relative natural density excluded by the quadratic, cubic or quartic test is **13/36**. The quartic test adds a set of density **1/36** beyond the earlier two tests. Every excluded prime divides no term on either Hosoya diagonal. The lower relative density of primes missing both diagonals is therefore at least 13/36. [Ordinary density declarations](HosoyaQuarticNaturalDensity.lean.in) · [Earlier density 1/3](JointExclusionDensity.md)

Let `C`, `Q` and `F` denote the cubic, quadratic and quartic exclusions. The quadratic test asks that −1 be a square and 11 a nonsquare modulo the prime. For degree $m=3,4$, let $D_m$ be the Dickson polynomial with parameter one. The degree-$m$ test asks that $D_m(x)=-3$ have a solution in the prime field and $11D_m(y)=27$ have none. A prime divisor of either diagonal supplies a target solution for every source solution. [Prime tests and divisor implication](HosoyaQuarticPrimeTests.lean) · [Dickson identities](HosoyaDicksonDivisorTests.lean)

The eight entries below give the densities with common denominator 288. The cubic event has probability 1/9 independently of the pair $(Q,F)$. The quartic event alone has density $7/32$. Quadratic and quartic exclusion overlap with density $3/16$. [Joint law](HosoyaQuarticExclusionDensity.lean)

| Quadratic | Quartic | Cubic absent | Cubic present |
| --- | --- | ---: | ---: |
| Absent | Absent | 184/288 | 23/288 |
| Absent | Present | 8/288 | 1/288 |
| Present | Absent | 16/288 | 2/288 |
| Present | Present | 48/288 | 6/288 |

## Counting signs in the common splitting field

The source quartic is $X^4-4X^2+5$. Multiplying the target equation by $11^3$ and setting $X=11y$ gives $X^4-484X^2-6655$. The scaled target has the required roots at every prime except possibly 11, which contributes zero to the limiting proportions. Take the joint splitting field of these two quartics, the earlier two cubics, and the quadratics for $i^2=-1$, $u^2=5$ and $v^2=11$. The four source roots are $\pm a,\pm u/a$, with $a^2=2+i$. The four target roots are $\pm b,\pm11iuv/b$, with $b^2=242+77v$. [Polynomials and separability](HosoyaQuarticRootTests.lean) · [Radical identities](HosoyaQuarticRadicals.lean)

An automorphism has five signs. The first three record its action on $i,u,v$. The next records the sign of the image of $a$ relative to $a$ or $u/a$, according as $i$ is fixed or negated. The last records the corresponding sign of $b$ relative to $b$ or $11iuv/b$, according as $v$ is fixed or negated. [Sign coordinates](HosoyaQuarticCoordinates.lean)

For each coordinate, one automorphism fixes both cubics pointwise, fixes all earlier roots and has no fixed root at that coordinate. The five witnesses come from the primes 563, 677, 541, 2281 and 661, respectively. Lean checks the 35 root counts in those five prime fields and the separability of each reduction. A simultaneous Frobenius lift gives one automorphism per prime for all seven polynomials. Left multiplication by each witness changes the specified sign, preserves the preceding signs and preserves both cubic fixed-root counts. Successive bisection gives equal weight to all 32 sign patterns for any weight depending on those two cubic counts. [Modular certificates](HosoyaQuarticModularWitnesses.lean) · [Fixed roots](HosoyaQuarticRootAction.lean) · [Finite weighted sums](HosoyaQuarticSignPatterns.lean) · [Simultaneous Frobenius lift](../../erdos/478/Erdos478SimultaneousModularWitness.lean)

The quadratic and quartic events occupy 23, 1, 2 and 6 sign patterns in the four rows above. In particular, the quartic test succeeds beyond the quadratic test exactly when the automorphism fixes $i,u,v,a$ and negates $b$. Removing the cubic exclusions leaves $(1/32)(8/9)=1/36$ of all primes. The prime-root mean theorem gives ordinary prime counts through the degree-one prime ideal theorem. [Event equivalences](HosoyaQuarticFixedEvents.lean) · [Weighted cubic independence](HosoyaQuarticCubicIndependence.lean) · [Prime-root mean theorem](../../erdos/478/Erdos478GaloisObservables.lean)

## Scope and checks

The pinned DeepMind question asks whether infinitely many distinct primes are values of $U_n=F_n+L_{n+1}=2F_n+F_{n+2}$. The lower diagonal in the divisor statement is indexed as $2F_{n+2}+F_n$ for $n\ge0$. The infinitude of prime values remains open. Moree and Stevenhagen studied the prime divisors of the recurrence beginning $3,1$, whose tail is $U_n$. Their calculation for the full divisor set assumes GRH. The finite union above has an unconditional ordinary density. [Canonical statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Ching et al.](https://arxiv.org/abs/2211.10788) · [Moree and Stevenhagen](https://jtnb.centre-mersenne.org/item/JTNB_2001__13_1_241_0/)

A separate computation at all 78,498 primes below one million reproduced the published count of 45,198 prime divisors. The quadratic and cubic tests excluded 26,225 primes. The three tests excluded 28,410, an increase of 2,185. The computation uses the Fibonacci multiplier order in its split or norm-one torus and evaluates Dickson traces by doubling. [Divisor criterion](HosoyaDicksonPrimeSupport.lean)

The formal statements use the namespace `Arxiv.«2211.10788».QuarticTests`. The core `joint_mean` works for any notebook prime average. The ordinary specialization supplies the degree-one prime ideal theorem from the pinned Tau Ceti port. The pins are Lean 4.33.1, mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and Formal Conjectures `f606af160664c5a10952e9a957b100a1cd45bbeb`. [Pinned analytic source](https://github.com/KitaKen1/simultaneous-primitive-roots/tree/bb3b4fff6bb0210a0f94fc535bf9adbf46ecc55a/lean) · [Analytic replay and provenance](../../erdos/478/FactorialDeficitDensity.md)

A clean build and independent kernel replay covered all 65 notebook modules in the dependency closure, including the ordinary prime ideal theorem adapter. The 282 transitive Formal Conjectures sources matched the pin. All 25 printed declarations use only `propext`, `Classical.choice` and `Quot.sound`. The live DeepMind issue and merged PR formalize the question. Searches of DeepMind, Open Math Agents and 15,209 Left to Solve records found no matching quartic density formalization. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/8156)

For the core, run the notebook replay with `HosoyaQuarticExclusionDensity`. The ordinary specialization uses the same analytic setup as the earlier joint density. Set `FC` to the pinned Formal Conjectures checkout and `PORT_LEAN` to the pinned port's `lean` directory. From the notebook root run the commands below. [Notebook replay](../../README.md#replay)

```sh
(cd "$PORT_LEAN" && lake build TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PrimeIdealTheorem \
  TauCeti.NumberTheory.ArithmeticDirichletSeries.ResidueDegree.NaturalDensity)
snapshot=$(mktemp -d)
git archive HEAD scripts/replay-research research | tar -x -C "$snapshot"
for input in "$snapshot/research/erdos/478/Erdos478NaturalDensity.lean" \
  "$snapshot/research/arxiv/2211.10788/HosoyaQuarticNaturalDensity.lean"; do
  cp "$input.in" "$input"
done
(cd "$FC" && lake env sh -ec '
  export LEAN_PATH="$1/.lake/build/lib/lean:$LEAN_PATH"
  export LEAN_SRC_PATH="$1/vendor:$1:$LEAN_SRC_PATH"
  python3 "$2/scripts/replay-research" HosoyaQuarticNaturalDensity
' sh "$PORT_LEAN" "$snapshot")
```

Codex assisted with the Lean proofs. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents/issues?q=Hosoya) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind)
