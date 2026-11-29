# Split prime divisors of the Lucas–Fibonacci sum

Let $U_n=2F_n+F_{n+2}$, the sequence in the DeepMind declaration. For a split prime $p>11$, let $\rho_p$ be the least positive index with $p\mid F_{\rho_p}$ and put $I_p=(p-1)/\rho_p$. The following ordinary density is **unconditional**:
$$
\lim_{X\to\infty}\frac{1}{\pi(X)}
\#\{11<p\le X:\ p\text{ split},\ \exists q\text{ prime},\
q\mid I_p,\ q>\lfloor\sqrt X/(\log X)^4\rfloor\}=0 .
$$
Here split means that 5 is a square modulo $p$. The denominator counts all primes up to $X$. [Moving coindex bound](HosoyaSplitLargeCoindexDensity.lean.in) · [Rank and subgroup index](HosoyaSplitCoindexEquivalence.lean)

For prime $q>11$, let $T_q(X)$ count primes $11<p\le X$ with $q\mid p-1$ for which $Z^{2q}+3Z^q+1$ splits into linear factors over $\mathbb F_p$. Assume that some $C\ge 0$ works for all sufficiently large $X$ and every prime $11<q\le\lfloor\sqrt X/(\log X)^4\rfloor$:
$$
 T_q(X)\le C\frac{X}{q(q-1)\log X}+C\sqrt X(\log X)^2 .
$$
Then the split prime divisors of $U_n$ have relative natural density
$$
 \frac{712671}{1569610}\prod_{\ell\text{ prime}}\left(1-\frac{\ell}{\ell^3-1}\right).
$$
The fixed-$q$ density of the source test is unconditionally $1/(2q(q-1))$ for each prime $q>11$. Individual limits leave the uniform estimate above open. The Lean endpoint counts split primes dividing either the canonical upper sequence or its lower neighbor. The previously verified support equivalence identifies those prime sets pointwise with the prime divisors of $U_n$. [Exact conditional limit](HosoyaSplitOrdinaryDensityCriterion.lean.in) · [Uniform polynomial test](HosoyaSplitUniformFieldTest.lean) · [Fixed-conductor density](HosoyaSplitFixedSourceDensity.lean) · [Equality of prime supports](HosoyaDicksonPrimeSupport.lean)

## Proof

At a regular split prime take discrete logarithms of the two coordinates used in the finite conductor tests. Their subgroup indices $u,v$ satisfy $u=I_p$, and $p$ divides a term exactly when $u\mid v$. Thus a prime surviving the tests on a finite set $S$ to depth $k$, but missing the sequence, has either a prime factor of $u$ outside $S$ or $\ell^{k+1}\mid u$ for some $\ell\in S$. For fixed $S$, the ordinary share of the latter union tends to at most $\sum_{\ell\in S}2/\ell^{k+1}$. [Index criterion](HosoyaSplitCoindexEquivalence.lean) · [Valuation witnesses](HosoyaSplitBoxEscape.lean) · [Loss from a finite box](HosoyaSplitSieveLoss.lean) · [Finite-depth approximation](HosoyaSplitDensityApproximation.lean)

In the short range, sum the assumed estimates over $Y<q\le\sqrt X/(\log X)^4$. The main terms telescope to at most $CX/(Y\log X)$ and the errors total at most $CX/(\log X)^2$. The existing intermediate-window estimate for primes with $q\mid p-1$ is unconditional. Beyond that window $\rho_p\le 2\sqrt X/(\log X)^2$. At most $R^2$ distinct primes divide the positive Fibonacci terms of index at most $R$, by $F_m\le 2^m$. These bounds close the gap below the earlier finite-box upper limit. [Range decomposition](HosoyaSplitObstructionRanges.lean.in) · [Short-range sum](HosoyaSplitSourceTail.lean.in) · [Fibonacci rank count](HosoyaSmallRankPrimeFactors.lean) · [Previous upper density](SplitDivisorUpperDensity.md)

Moree and Stevenhagen computed the Lagarias prime-divisor density under GRH, including this split contribution. The formal result isolates a source-polynomial counting input. Derivation of that uniform estimate from a number-field zeta hypothesis and infinitude of prime **values** of $U_n$ remain open here. [Moree and Stevenhagen, §§3–4](https://arxiv.org/pdf/math/9912253#page=8) · [Canonical prime-values declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean)

## Checks and replay

An integer check enumerated 11,004 regular split primes up to 250,000. Exactly 5,734 satisfied the subgroup criterion. The box for $S=\{2,3,5,7,11\}$ retained 6,507, 5,944 and 5,878 primes at depths one, two and three. Every extra prime supplied an omitted or deep valuation. The calculations separately checked 268 recurrence orbits and 462 finite-field splitting tests.

Use the port's `lean/` directory at the pinned commit below. From a notebook checkout, materialize the six external-input templates and the ordinary prime ideal theorem in a disposable snapshot. Run the focused replay in the pinned Formal Conjectures Lake environment. [Port with package settings](https://github.com/KitaKen1/simultaneous-primitive-roots/tree/bb3b4fff6bb0210a0f94fc535bf9adbf46ecc55a/lean) · [Notebook replay](../../README.md#replay)

~~~sh
(cd "$PORT_LEAN" && lake build SimultaneousPrimitiveRoots.Hooley.GRHMain \
  TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PrimeIdealTheorem \
  TauCeti.NumberTheory.ArithmeticDirichletSeries.ResidueDegree.NaturalDensity)
snapshot=$(mktemp -d)
git archive HEAD scripts/replay-research research | tar -x -C "$snapshot"
topic="$snapshot/research/arxiv/2211.10788"
for name in HosoyaSplitObstructionRanges HosoyaSplitSourceTail HosoyaSplitTailProportion \
  HosoyaSplitLargeCoindexDensity HosoyaSplitDensityFromSourceBounds HosoyaSplitOrdinaryDensityCriterion; do
  cp "$topic/$name.lean.in" "$topic/$name.lean"
done
adapter="$snapshot/research/erdos/478/Erdos478NaturalDensity.lean"
cp "$adapter.in" "$adapter"
(cd "$FC" && lake env sh -ec '
  export LEAN_PATH="$1/.lake/build/lib/lean:$LEAN_PATH"
  export LEAN_SRC_PATH="$1/vendor:$1/ported:$1:$LEAN_SRC_PATH"
  python3 "$2/scripts/replay-research" HosoyaSplitOrdinaryDensityCriterion
' sh "$PORT_LEAN" "$snapshot")
~~~

Lean 4.33.1 rebuilt and independently kernel-replayed 242 notebook modules, including the declaration audit. All 923 axiom reports, including 45 named declarations, used at most `propext`, `Classical.choice` and `Quot.sound`. All 283 recursively resolved Formal Conjectures sources matched the pinned commit, including umbrella imports. The 355 external modules used by this endpoint matched the previously kernel-checked source, object and build-input receipts at the pinned port.

Before publication the pinned Lucas–Fibonacci file matched the live DeepMind blob. The broad searches returned the original issue and formalization, and no matching Open Math Agents issue or pull request. The Left to Solve scan covered 26,204 solved entries. Earlier notebook work gives the unconditional upper bound. The result here identifies a sufficient uniform splitting-polynomial estimate for equality and proves the large-coindex estimate without hypotheses. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Canonical formalization](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [Earlier upper bound](https://github.com/vincentkoc/solved-conjectures/pull/772) · [Left to Solve](https://www.lefttosolve.com/api/solved?source=deepmind)

Codex assisted with the formalization.
