# Splitting fields of the Hosoya cubic divisor obstruction

Let $A=X^3-3X+3$ and $B=X^3-363X-3267$. The splitting field of $AB$ over $\mathbb Q$ has degree **18**. Exactly **two** rational automorphisms fix the source splitting field pointwise and move every root of the target. These counts give the finite Galois calculation for the cubic divisor test. [Lean proof](HosoyaCubicSplittingFields.lean)

## Which primes the test concerns

For a prime $p\ne11$, the existing cubic obstruction holds exactly when $A$ has a root and $B$ has none over $\mathbb F_p$. The substitution is $B(11y)=121(11y^3-33y-27)$. A prime that passes this obstruction divides no term on either Hosoya diagonal. The pinned DeepMind question asks whether infinitely many *distinct primes are values* of $U_n=2F_n+F_{n+2}$. That question remains open. [Divisor test](HosoyaDicksonDivisorTests.lean) · [Pinned conjecture](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Ching et al.](https://arxiv.org/abs/2211.10788)

## Field and automorphism counts

1. $A$ has three distinct simple roots modulo 353, namely 207, 231 and 268. Hensel's lemma lifts them to three distinct roots in $\mathbb Q_{353}$. A root of the monic polynomial $B$ in this field would be integral and reduce to a root modulo 353. An exhaustive prime-field check excludes one. Thus $B$ stays irreducible over the rational splitting field $K$ of $A$.
2. Reduction modulo 2 proves $A$ irreducible over $\mathbb Q$. Its root differences supply $d\in K$ with $d^2=-135$. The cubic and the quadratic $X^2+135$ force 3 and 2 to divide $[K:\mathbb Q]$. The faithful action on the three roots gives the matching upper bound of six.
3. The discriminant of $B$ is $847^2(-135)$. After adjoining any one root of $B$ to $K$, the quadratic factor therefore splits. The target splitting field over $K$ has degree three, and the complete tower is a splitting field for $AB$.
4. The relative Galois group has order three. If an automorphism fixes a target root, its fixed subalgebra strictly contains $K$ because $B$ is irreducible over $K$. There are no intermediate subalgebras in this prime-degree extension. Only the identity can fix a root. Restriction of scalars identifies the other two automorphisms with the stated rational ones.

The fraction $2/18$ counts automorphisms. A density statement about rational primes would need a Frobenius comparison at the good primes and a prime-distribution theorem. Moree and Stevenhagen already studied prime divisors of this recurrence by means of splitting fields and obtained a density for the full divisor set under GRH. No priority or prime-density claim is made here. [Earlier notebook result](DicksonPrimeSupport.md) · [Moree and Stevenhagen](https://arxiv.org/pdf/math/9912253)

The declarations are in `Arxiv.«2211.10788».CubicFields`. The main results are `target_irreducible_over_source`, `joint_splitting_degree`, `rational_root_free_count` and `cubic_obstruction_iff`. The source comparison covers the pinned and live DeepMind statement. Searches of DeepMind and Open Math Agents issues and PRs and the Left to Solve solved records found no matching formalization. Codex assisted with the proof. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [OMA search](https://github.com/lefttosolve2/open-math-agents/issues?q=Hosoya+cubic) · [LTS solved records](https://lefttosolve.com/api/solved?source=deepmind)

A fresh Lean 4.33.1 build and independent kernel replay checked 3 notebook modules. All 24 named axiom reports used only `propext`, `Classical.choice` and `Quot.sound`. All ten exported proof declarations in the new module have an axiom report. Run the focused notebook replay with `HosoyaCubicSplittingFields`. [Replay instructions](../../README.md#replay)
