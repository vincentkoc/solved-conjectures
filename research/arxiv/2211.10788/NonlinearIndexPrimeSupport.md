# Prime divisors at nonlinear Lucas–Fibonacci indices

Let \(U_m=F_m+L_{m+1}=2F_m+F_{m+2}\). Fix any \(P\in\mathbb Z[X]\) of degree \(d\ge2\). Among primes \(p\le X\), the proportion dividing at least one \(U_m\) with \(m=P(z)\ge0\) for some integer \(z\) tends to zero. In particular, the set of all prime factors of \(U_{n^2}\) has relative natural density zero. The result is unconditional and includes polynomials with negative coefficients. The infinitude of primes equal to a term of the full sequence remains open. [Theorem](HosoyaNonlinearPrimeSupport.lean.in) · [Canonical sequence and prime-values declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Ching, Flórez, Luca, Mukherjee and Saunders](https://arxiv.org/abs/2211.10788)

For comparison, Moree and Stevenhagen obtained a positive density under GRH for prime divisors of the unrestricted Lagarias sequence. Its terms from index one onward are \(U_0,U_1,\ldots\). The earlier quadratic-parameter result in this notebook characterizes congruence tests for equality with individual values. The density here counts primes dividing terms, with arbitrary cofactors. [Moree and Stevenhagen](https://jtnb.centre-mersenne.org/item/JTNB_2001__13_1_241_0/) · [Quadratic-parameter congruence tests](https://github.com/vincentkoc/solved-conjectures/pull/835)

## A finite product

Choose any finite set \(S\) of odd auxiliary primes and put \(D=\prod_{q\in S}q\). Write \(k_q=|P(\mathbb F_q)|\). A sampled prime passes the test if at least one of the projective index forms of degree \(D\), with offset in \(P(\mathbb Z/D\mathbb Z)\), has a root modulo that prime. Every prime divisor at an index in the theorem passes. The exact relative density of passing primes is
\[
  \prod_{q\in S}\left(1-\frac{q+1-k_q}{q^2}\right).
\]
In the affine Galois model a pass means that \(P(x)s-t+ai=i\) has a solution in \(x,i\bmod D\). The Chinese remainder theorem separates both coordinates across the auxiliary primes. At a prime \(q\), a slope \(a\ne1\) always gives a solution. At slope one the allowed offsets supply exactly \(k_q\) targets when \(s\ne0\), and one when \(s=0\). [Local factor](HosoyaPolynomialIndexMotions.lean) · [Chinese remainder theorem for the two witnesses](HosoyaPolynomialIndexChineseRemainder.lean) · [Ordinary prime density](HosoyaPolynomialSupportSieve.lean.in)

## Why the product tends to zero

The first difference \(P(X+1)-P(X)\) has positive degree. After monic normalization, choose an irreducible factor \(A\). Beyond the finitely many leading-coefficient primes, any root of \(A\bmod q\) gives \(P(x+1)=P(x)\) modulo \(q\). The prime-root Mertens mean of \(A\) is one. It gives, above every cutoff, a finite block of such primes with reciprocal sum at least \(1/(2\deg A)\). [Collision primes](HosoyaCollisionPrimeWitnesses.lean) · [Reciprocal mass](HosoyaPrimeRootReciprocals.lean) · [First root moment](../../erdos/478/Erdos478CoprimeRootMoments.lean)

At a collision prime, let \(m=q-k_q\). At most \(2m\) fibres have cardinality different from one. A polynomial that vanishes at these exceptional values except for one missing value distinguishes the sums over \(P(x)\) and \(x\). Every polynomial of degree below \(q-1\) sums to zero on the prime field. Applying this to the test polynomial and its composition with \(P\) gives \(q-1\le2dm\). The resulting local loss is at least \(1/(2dq)\). Disjoint blocks of collision primes make the sum of the losses arbitrarily large, so their survival products can be arbitrarily small. Classical value-set bounds give sharper constants. [Finite-field argument](HosoyaPolynomialValueSetGap.lean) · [Accumulation of losses](HosoyaPolynomialDivergentLoss.lean) · [Mullen, Wan and Wang on value sets](https://www.math.uci.edu/~dwan/Reduced.pdf)

Direct recurrence checks covered the 1,224 primes \(11<p\le10000\). For index polynomials \(n^2,n(n+1),n^3+n,n^4+n\), respectively 178, 124, 258 and 206 divided some term. Using all ten odd auxiliary primes through 31, respectively 624, 607, 749 and 680 passed the finite sieve. Every observed divisor passed.

## Verification

Independent Lean 4.33.1 kernel replay checked 103 notebook modules. The generated comparison matched 46 named declarations, including the pinned prime-values predicate, the all-prime denominator and the square-index statement. One of 356 axiom reports was axiom-free. The rest used only `propext`, `Classical.choice` and `Quot.sound`. The 282 recursively resolved Formal Conjectures sources matched the pin. All 197 transitive external modules used by the proof matched their source and kernel receipts in the checked 522-module port. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [Prime ideal theorem and natural density sources](https://github.com/KitaKen1/simultaneous-primitive-roots/tree/bb3b4fff6bb0210a0f94fc535bf9adbf46ecc55a/lean)

Set `FC` to the pinned Formal Conjectures checkout and `PORT_LEAN` to the cited port’s Lean directory. From the notebook, run

~~~sh
(cd "$PORT_LEAN" && lake build \
  TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PrimeIdealTheorem \
  TauCeti.NumberTheory.ArithmeticDirichletSeries.ResidueDegree.NaturalDensity)
snapshot=$(mktemp -d)
git archive HEAD scripts/replay-research research | tar -x -C "$snapshot"
topic="$snapshot/research/arxiv/2211.10788"
for name in HosoyaProgressionOrdinaryRootLaw HosoyaPolynomialSupportSieve HosoyaNonlinearPrimeSupport; do
  cp "$topic/$name.lean.in" "$topic/$name.lean"
done
adapter="$snapshot/research/erdos/478/Erdos478NaturalDensity.lean"
cp "$adapter.in" "$adapter"
(cd "$FC" && lake env sh -ec '
  export LEAN_PATH="$1/.lake/build/lib/lean:$LEAN_PATH"
  export LEAN_SRC_PATH="$1/vendor:$1/ported:$1:$LEAN_SRC_PATH"
  python3 "$2/scripts/replay-research" HosoyaNonlinearPrimeSupport
' sh "$PORT_LEAN" "$snapshot")
~~~

Codex assisted with the formalization.
