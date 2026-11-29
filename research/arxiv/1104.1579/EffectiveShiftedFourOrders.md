# Effective Jones factor-order bounds at shifted gcd four

Let $P_{m,j}=m+X+\cdots+X^j$ with integers $m\ge3$ and $j\ge1$. Suppose $P_{m,j}$ is reducible over $\mathbb Q$ and $\gcd(j+1,\lambda(m-1))=4$, where $\lambda$ is the Carmichael function. Set $d=\gcd(j,\lambda(m))$ for that same degree. Either $m=u(u^2-u+1)$ for some integer $u\ge2$, or
$
m\le(2^d+3)^{2d-1}.
$
In particular this gives a computable upper bound on every exception to the cubic family for any prescribed cutoff $B$ on $d$. The earlier theorem gave finiteness for fixed $B$. For **every $3\le B\le10$**, a coefficient admits such a witness with $d\le B$ exactly when it belongs to the cubic family. The earlier cutoffs $B=1,2$ each give only $m=6$. [Coefficient bound](CunninghamJonesEffectiveFourthOrder.lean) · [Classification through ten](CunninghamJonesFourthOrderSmallCutoffs.lean) · [Previous finiteness theorem](BoundedShiftedFourCoefficients.md)

## Prescribed Jones coefficients

For odd $t\ge3$, Jones uses $m_t=2(2^t+1)/3$. Off the cubic family the same degree must satisfy
$
t\le(d+1)(2d-1).
$
In particular $d\ge(\sqrt{8t+9}-1)/4$. For each $T\ge1$, at most $3(\lfloor\log_2 T\rfloor+1)$ parameters $t\le T$ admit a shifted-gcd-four witness violating this inequality. Indeed a violation puts $m_t$ in the cubic family. Within each residue class modulo three, successive cubic parameters more than double. [Parameter and counting theorems](CunninghamJonesEffectiveFourthOrder.lean) · [Gap between cubic parameters](CunninghamJonesDyadicCubicParameters.lean)

## The orbit estimate

A noncubic witness with $d\le B$ yields $k\ge2$, a sign $b=\pm1$ and a depth $2\le n<d'$ with $d'\le B$. Set $S_0=1$, $S_1=X+b$ and $S_{i+2}=XS_{i+1}+S_i$. The coefficient is $S_n(k)S_{n+1}(k)$, with $S_n(k)\mid k^{d'}+1$ and $S_{n+1}(k)\mid k^{d'}-1$. One of $i=n,n+1$ is odd and at least three. For that index $S_i$ has a real root $x$ of absolute value below one. [Factor-pair orbit](CunninghamJonesBoundedFourth.lean) · [Interior root](CunninghamJonesOrbitParameterPolynomials.lean)

Modulo $S_i$, multiplication by $X$ takes $S_0$ to $S_1-bS_0$ and takes $S_j$ to $S_{j+1}-S_{j-1}$ for $j\ge1$, with the terminal term $S_i$ equal to zero. Each step at most doubles the total absolute coefficient mass. Thus $X^{d'}\pm1$ has an expansion in $S_0,\ldots,S_{i-1}$ with total mass at most $2^{d'}+1$. Its vector is nonzero because evaluation at $x$ gives $x^{d'}\pm1\ne0$. [Reduction in the orbit basis](CunninghamJonesOrbitPowerReduction.lean)

At $k\ge2$ the $S_j(k)$ are positive, and $(k-1)S_j(k)\le S_{j+1}(k)$. If $k>2^{d'}+2$, the largest occupied coordinate in the expansion dominates the sum of all smaller ones. The whole expansion has absolute value strictly less than $S_i(k)$ by the same growth inequality. Divisibility makes it zero modulo $S_i(k)$, a contradiction. This proves $k\le2^{d'}+2$. Since $S_j(k)\le(k+1)^j$, multiplying the two coordinate bounds gives the claimed coefficient cutoff. For $d'\le10$ Lean checks every remaining integer parameter and depth under these explicit bounds. No pair satisfies both divisibilities. Every cubic coefficient itself has a degree-three witness. [Integer parameter bound](CunninghamJonesOrbitParameterCutoff.lean) · [Finite verification](CunninghamJonesFourthOrderSmallCutoffs.lean)

The congruences themselves allow a noncubic example at $d=27$. Take $m=2289$, $j=27$ and $(k,s,n)=(5,4,2)$. The orbit gives $(u,v)=(21,109)$, both power divisibilities hold, and the actual shifted and unshifted gcds are 4 and 27. The pair also satisfies all three necessary factor-order congruences. This certifies a limit of the tests. Whether this degree gives a polynomial factorization is a separate question. [Checked arithmetic example](CunninghamJonesFourthOrderSmallCutoffs.lean)

## Scope and replay

Jones's polynomial Conjecture 4.1 predicts exactly one reducible degree $j=t$ over its prescribed range. The results here restrict possible reducible degrees with shifted gcd four. The pinned DeepMind declarations concern prime seeds of exact integer chain length for each of the two recurrences. Both infinitude statements and the full prescribed polynomial conjecture remain open. [Jones, Conjecture 4.1](https://arxiv.org/pdf/1104.1579#page=7) · [Pinned declarations](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/4765)

Run the dependency closure from the notebook with the pinned Lean 4.33.1 environment.

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" CunninghamJonesFourthOrderSmallCutoffs)
~~~

Lean 4.33.1 rebuilt and independently kernel-checked all 22 notebook modules in the cutoff theorem’s closure. All 282 transitive Formal Conjectures sources matched the pin byte for byte. The 23 named axiom reports in the six proof files used only `propext`, `Classical.choice` and `Quot.sound`.

Codex assisted with this formalization.
