# Rational roots across all degrees for almost every Jones parameter

For an odd parameter $t\ge3$, let $m_t=2(2^t+1)/3$ and $P_{t,j}(x)=m_t+x+\cdots+x^j$. Apart from $O((T\log T)^{1/3})$ parameters through $T$, the following equivalence holds **simultaneously in all degrees $j\ge2$**: a rational number $x$ is a root of $P_{t,j}$ if and only if $j=t$ and $x=-2$. The exceptional set has natural density zero and hence relative density zero among odd parameters. Degree one always has the root $-m_t$. The result controls linear factors. Jones’s full Conjecture 4.1 also concerns factorizations with two higher-degree factors. [Uniform rational-root classification](CunninghamJonesRationalRootParameters.lean) · [Jones, Conjecture 4.1](https://arxiv.org/pdf/1104.1579#page=7)

The count includes multiplicity in the degree. Write $d(u)=1+\lfloor\log_2(12(u+1))\rfloor$. Every off-diagonal rational root in degree $j\ge2$ forces $j^3\le8d(j)t$. The number of pairs $(t,j)$ of this kind with $t\le T$ is at most
\[
3\big((8d(T)T)^{1/3}+2\big).
\]
Thus the aggregate result also covers the small degrees left open by the earlier individual criterion $j(j+1)\ge t$. [Cubic degree restriction](CunninghamJonesCubicRootRange.lean) · [Pair count](CunninghamJonesRootPacking.lean) · [Earlier quadratic restriction](JonesReducibilityRange.md)

## The dyadic equation

Every rational root has the form $-2y$ with $y$ a positive integer and $j$ odd. The geometric sum identity gives
\[
 y+3\cdot2^j y^{j+1}=1+2^t(2y+1),\qquad (2y-1)^j<2^t .
\]
At a fixed $j$, two root magnitudes $2y,2z$ for parameters $s<t$ satisfy $y\equiv z\bmod 2^s$. Increasing the precision of the fixed-point congruence one bit at a time proves this even when the roots differ. The exact equation makes them unequal, and $2y<2^s$. It follows that $2z\ge 2y+2^{s+1}$ and $j(s+1)<t$. [Integral root data](CunninghamJonesLinearFactors.lean) · [Separation at fixed degree](CunninghamJonesRationalRootLifts.lean)

To recover longer blocks, start with $K_0=1$ and set $K_{n+1}=1+3ZK_n^{j+1}$. Then $y\equiv K_n(-2^j)\bmod 2^{j(n+1)}$ whenever $j(n+1)\le t$. Evaluating at the positive real number $1/(12(j+1))$ bounds the coefficient of degree $i$ by $2(12(j+1))^i$. The degree-$n$ coefficient in $K_n$ is positive. For odd $n$ with $8(12(j+1))^n\le2^j$, the partial sum through $n$ at $-2^j$ is negative, with magnitude at most half the modulus. Its positive lift therefore satisfies $2y\ge2^{j(n+1)}$. Choosing $n$ on the order of $j/d(j)$ and using the magnitude inequality gives the cubic bound. [Coefficient estimates](CunninghamJonesRootIteration.lean) · [Congruence](CunninghamJonesIteratedRootCongruence.lean) · [Signed digit estimate](CunninghamJonesNegativeDigits.lean)

## Counting all parameter–degree pairs

For each exceptional pair put $b=\lfloor\log_2\lfloor T/t\rfloor\rfloor$. Record the integers $j2^{\lfloor b/3\rfloor}$ and $b\bmod3$. The odd part of the first integer recovers $j$ and its power of two, so the two integers determine $b$. In that dyadic band the separation bound allows at most one parameter for this degree. The cube of the first integer is at most $8d(T)T$ because $2^b t\le T$. This proves the count without a separate loss for summing over the bands. [Injection and cardinality](CunninghamJonesRootPacking.lean)

The pinned DeepMind predicates ask for infinitely many prime integer seeds of each prescribed exact length. The rational-root result concerns the polynomial question in the same paper. [Canonical integer predicates](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean)

An independent Newton-lifting calculation tested all odd parameters through 65,536 and all possible off-diagonal rational-root degrees at least two. Across 417 degree and parameter bands it found no extra root. It also checked 553 instances of the positive-lift inequality.

Lean 4.33.1 rebuilt and independently kernel-replayed nine notebook modules. The audit named 48 declarations and produced 71 axiom reports, including five axiom-free reports. Every reported axiom was among `propext`, `Classical.choice` and `Quot.sound`. All 282 recursively compiler-resolved Formal Conjectures sources, including the top-level imports, matched the pinned commit.

The live DeepMind file matched the pinned integer-chain statements. The Left to Solve DeepMind export contained 26,939 entries, including three reductions for those statements and three separate OEIS problems. Searches of open and closed DeepMind and Open Math Agents issues and PRs found no matching rational-root bound. Earlier notebook results cover the quadratic degree restriction, degrees coprime to the constant term’s totient, and a different polynomial chain starting at $a(X-1)$. [Original issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Canonical statements](https://github.com/google-deepmind/formal-conjectures/pull/4770) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind) · [Open Math Agents reduction](https://github.com/lefttosolve2/open-math-agents/pull/9857) · [Quadratic restriction](https://github.com/vincentkoc/solved-conjectures/pull/93) · [Coprime degrees](https://github.com/vincentkoc/solved-conjectures/pull/553) · [Rational roots in the other family](https://github.com/vincentkoc/solved-conjectures/pull/336)

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" CunninghamJonesRationalRootParameters)
~~~

Codex assisted with the formalization.
