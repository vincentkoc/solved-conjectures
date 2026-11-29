# Bounded Jones factor orders at shifted gcd four

Let $P_{m,j}=m+X+\cdots+X^j$ for $m\ge3$ and $j\ge1$, and let $\lambda$ denote the Carmichael function. Fix $B$. Count a coefficient $m$ if some **single** degree $j$ makes $P_{m,j}$ reducible over $\mathbb Q$ and satisfies
$$
\gcd(j+1,\lambda(m-1))=4,\qquad d=\gcd(j,\lambda(m))\le B.
$$
Four is the least possible shifted gcd for reducibility. The coefficients have the following classification. [Formal predicates and classification](CunninghamJonesBoundedFourth.lean) · [Lower bound on the shifted gcd](JonesGrowingOrderObstructions.md)

| Bound | Coefficients |
| --- | --- |
| $B=1$ or $2$ | Exactly $m=6$. |
| $B=3$ | Exactly $m=u(u^2-u+1)$ for integers $u\ge2$. The first three are $6,21,52$. |
| Each fixed $B\ge3$ | The same cubic family, together with at most finitely many other coefficients. The theorem does not enumerate these exceptions. |

Every coefficient in the cubic family has a degree-three witness with root $-u$. The earlier unrestricted count allowed $O(N^{1/5})$ noncubic exceptions through $N$. Fixing an upper bound on $d$ makes the entire noncubic exceptional set finite, even as the witnessing degree varies. [Cubic witnesses](CunninghamJonesFourthOrderFamily.lean) · [Unrestricted coefficient count](MinimalShiftedOrderCoefficients.md)

## Why the exceptions are finite

A factorization supplies ordered coprime constants $1<u<v$ with $uv=m$. The same pair satisfies $u^{2d}\equiv1\bmod v$, $v^{2d}\equiv1\bmod u$, and $u^4\equiv1\bmod(m-1)$. The last congruence yields $v^2-kuv-u^2=-k$ for some positive $k$. Reducing this equation modulo $v$ and $u$ gives $k\equiv u^2\bmod v$ and $-k\equiv v^2\bmod u$. Since $4\mid j+1$, both $j$ and $d$ are odd. Hence
$$
v\mid k^d-1,\qquad u\mid k^d+1.
$$
At $k=1$ the second divisibility forces $u=2$, and the equation gives $v=3$. [Paired factor congruences](CunninghamJonesJointFactorOrders.lean) · [Signed Pell equation](CunninghamJonesFourthOrderFamily.lean)

For $k\ge2$, primitive descent puts $(u,v)$ at depth $n$ of the recurrence $(x,y)\mapsto(y,ky+x)$ from $(1,k\pm1)$. Its larger coordinate is at least $k^n$. Since $v\mid k^d-1$, the depth satisfies $n<d$. Depth zero has first coordinate one. At depth one the signed equation gives $m=u(u^2-u+1)$. With $d\le3$, the only remaining depth is two and $d=3$. There $v=(k^2+1)(k\pm1)+k$. On the plus branch $v>k^3-1$. On the minus branch $v<k^3-1<2v$. Both exclude the required divisibility. [Primitive orbit descent](CunninghamJonesFourthOrderOrbits.lean) · [Related Pell equations in Keskin, Ged and Erduvan](https://dergipark.org.tr/en/pub/gujs/article/1378010)

At a fixed depth $n\ge2$, one coordinate has odd index $i\ge3$ in the polynomial recurrence $S_0=1$, $S_1=X\pm1$, $S_{i+2}=XS_{i+1}+S_i$. In either branch $S_i$ is monic and has a real root strictly inside the unit circle. For the plus branch it changes sign between $-1$ and $0$, and for the minus branch between $0$ and $1$. Thus $S_i(X)$ cannot divide $X^{2d}-1$. For integer $k$, however, both coordinates must divide $k^{2d}-1$. Infinitely many such specializations would imply polynomial divisibility by the monic division theorem in mathlib. There are only finitely many choices of $d\le B$, depth $n<d$ and branch. [Orbit polynomials](CunninghamJonesOrbitParameterPolynomials.lean) · [Pinned mathlib divisibility theorem](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Polynomial/Basic.lean#L384)

## Scope and replay

Jones's polynomial Conjecture 4.1 prescribes a specific coefficient and range of degrees. The classification above applies to two degree-gcd restrictions and leaves that conjecture open. The pinned DeepMind theorems ask for infinitely many **integer prime seeds** of every exact positive chain length with the next term nonprime. Both infinitude questions remain open. [Jones, Conjecture 4.1](https://arxiv.org/pdf/1104.1579#page=7) · [Pinned predicates](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/4765) · [Related Open Math Agents reduction](https://github.com/lefttosolve2/open-math-agents/pull/23162)

Run from the notebook with the pinned Lean 4.33.1 checkout.

```sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" CunninghamJonesBoundedFourth)
```

Lean 4.33.1 rebuilt and independently kernel-checked all 17 notebook modules. All 282 transitive Formal Conjectures sources matched the pin byte for byte. The nine named axiom reports in the two new modules used only `propext`, `Classical.choice` and `Quot.sound`.

Codex assisted with this formalization.
