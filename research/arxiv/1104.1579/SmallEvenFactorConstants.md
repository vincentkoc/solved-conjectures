# A quadratic degree gap for small even Jones factor constants

For odd $t\ge3$ and positive $j$, let $P_{t,j}(x)=2(2^t+1)/3+x+\cdots+x^j$. Let $A$ be its unique monic irreducible factor in $\mathbb Z[x]$ with even constant term, write $d=\deg A$, and suppose $|A(0)|\le2^e$. Below the prescribed degree, $j<t$ forces
\[
t\le e^2+2e+2 .
\]
Above it, let $s=t+1$ and $z_+=\max(z,0)$. Then
\[
\big((t-2)s-(j+1)e\big)_+^2
\le (t-2)^2\big(8s(\lfloor\log_2 s\rfloor+e+3)+9\big).
\]
These bounds allow arbitrary factorizations of the odd part of the Jones constant. [Both degree ranges](CunninghamJonesSmallEvenConstants.lean) · [Existence and uniqueness of the factor](CunninghamJonesMacroscopicFactor.lean)

In particular, fix any integer $H\ge1$. At **every** odd $t\ge(64(H+1)^2)^2$, simultaneously for all $e$ with $e^2+2e+3\le t$, any off-diagonal degree with such an even factor satisfies
\[
j>t,\qquad (j+1)e\ge\frac{H}{H+1}(t-2)(t+1).
\]
For fixed $e\ge1$ this gives $j+1\ge (1-o(1))t^2/e$ as $t$ increases, and the error is uniform in the indicated growing range of $e$. At $j=t$, the factor is $X+2$. For constant two a separate congruence already forces $j\equiv t\bmod t(t+1)$. The quadratic gap here applies to every allowed even constant. [Uniform gap](CunninghamJonesQuadraticDegreeGap.lean) · [Constant-two congruence](JonesComplementaryOrders.md)

## The weighted determinant

Put $u=|A(0)|$ and $s=1+\min(t,j)$. At $j\ne t$, the exact dyadic valuation gives $2^s\mid A(-2)$ and $A(-2)\ne0$. All complex roots $z_i$ of $A$ have norm greater than one, and $\prod_i|z_i|=u$. In the auxiliary Vandermonde determinant, bound each row using its own root norm. Each determinant term uses a row once. With $k$ auxiliary points and $N=d+k$ columns, the resulting product bound is $u^N$. The auxiliary-circle estimate then gives
\[
|A(-2)|^k\le 2^{(k+1)d}\,4^{k^2}\,N!\,u^N .
\]
The earlier near-linear degree theorem uses one maximum radius and assumes a lower bound on $j/(t+1)$. Both versions of the determinant estimate remain available. [Row bounds](CunninghamJonesAuxiliaryVandermonde.lean) · [Circle evaluation](CunninghamJonesAuxiliaryEvaluation.lean) · [Constant-term certificate](CunninghamJonesFactorConstantCertificate.lean) · [Earlier slope-dependent result](JonesNearLinearFactor.md)

Take $g=(s-d)_+$. If $g>0$, choose $k=\lceil g/4\rceil$, so $d+k\le s$ and $0\le4k-g\le3$. Taking binary logarithms and using $g^2-(4k-g)^2=8kg-16k^2$ yields
\[
g^2\le8s\big(\lfloor\log_2 s\rfloor+\lfloor\log_2 u\rfloor+3\big)+9.
\]
Together with $2^{(t-2)d}\le u^{j+1}$ this proves the estimate above the diagonal. Below it, the elementary bound $|A(-2)|\le3^du$ gives $j+1\le 2d+e$, hence $(t-2)d\le (2d+e)e$. Cancelling $d\ge1$ proves the first assertion. [Deficit estimate](CunninghamJonesDegreeDeficit.lean) · [Slope and constant bounds](CunninghamJonesSlopeConstantBounds.lean)

Jones's Conjecture 4.1 asks for the complete list of reducible degrees. These restrictions on one irreducible factor allow a nonconstant complementary factor off the diagonal. The pinned DeepMind statements instead prescribe prime seeds for exact lengths of integer chains. Those infinitude problems remain open. [Jones, §4](https://arxiv.org/pdf/1104.1579#page=7) · [Pinned predicates](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean)

Independent integer polynomial factorization checked 884 parameter–degree pairs: 564 below the diagonal, 296 above it and 24 diagonal controls. Every factorization multiplied back to the input. The off-diagonal cases also passed 4,300 determinant bounds at five choices of $k$.

Lean 4.33.1 rebuilt and independently kernel-replayed 25 notebook modules, including the earlier near-linear theorem against the generalized determinant lemmas. The separate audit checked 25 named declarations. All 86 axiom reports used at most `propext`, `Classical.choice` and `Quot.sound`. Two were axiom-free. All 282 recursively compiler-resolved Formal Conjectures sources matched the pinned Git blobs, including the umbrella imports.

The live DeepMind statement matched its pinned Git blob. Searches across open and closed DeepMind and Open Math Agents issues and PRs and 27,005 Left to Solve records found no matching quadratic degree bound. Earlier notebook results identify the even-constant factor and bound its degree by a discriminant. The earlier near-linear estimate assumes a slope bound and does not give the displayed quadratic lower bound for small constants. [Source PR](https://github.com/google-deepmind/formal-conjectures/pull/4765) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind) · [Even-constant factor](https://github.com/vincentkoc/solved-conjectures/pull/751) · [Discriminant bound](https://github.com/vincentkoc/solved-conjectures/pull/758) · [Near-linear estimate](JonesNearLinearFactor.md)

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" CunninghamJonesQuadraticDegreeGap CunninghamJonesNearLinearFactor)
~~~

Codex assisted with the formalization.
