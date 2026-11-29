# Growing order obstructions for reducible Jones polynomials

Let $P_{m,j}(X)=m+X+\cdots+X^j$, and let $\lambda(m)$ denote the Carmichael function. For almost every coefficient $m$, every positive degree $j$ for which $P_{m,j}$ is reducible over $\mathbb Q$ satisfies **both** inequalities
$$
 \gcd(j,\lambda(m))>B(m),\qquad \gcd(j+1,\lambda(m-1))>B(m),
$$
where $B(m)=\max(0,\lfloor\log_2(\lfloor\log_2m\rfloor)/24\rfloor-1)$ for $m\ge2$. The set of exceptional coefficients has natural density zero. For $N\ge 2^{2^{24}}$, its count through $N$ is at most $2N^{3/4}$. The union includes all positive degrees, even when the degree exceeds $N$. [Growing cutoff, count and density](CunninghamJonesGrowingOrderDensity.lean)

There is also a sharp statement for each individual coefficient. If $m\ge3$ and $P_{m,j}$ is reducible, then $\gcd(j+1,\lambda(m-1))\ge4$. The cubic $21+X+X^2+X^3$ has the root $-3$, and $\gcd(4,\lambda(20))=4$. [Factor orders and sharp example](CunninghamJonesJointFactorOrders.lean)

## Counting coefficients

For a fixed cutoff $B$, count $m$ with $3\le m\le N$ for which **either** gcd is at most $B$ in at least one reducible degree. For every integer $K\ge1$ the count is at most
$$
 2B\lfloor\sqrt N\rfloor\lfloor N^{1/K}\rfloor
 \quad\text{when } N\ge2^{2^{3K(B+1)}}.
$$
In particular, for each fixed $B$ and $\epsilon>0$, the count is eventually at most $2B N^{1/2+\epsilon}$. The earlier estimate $\lfloor\sqrt N\rfloor+4\lfloor\sqrt[3]N\rfloor$ remains sharper when only the first gcd is restricted to divisors of two. [Uniform count](CunninghamJonesBoundedOrderCount.lean) · [Earlier two-divisor case](JonesCarmichaelCoefficients.md)

Take the constant terms $u\le v$ of a monic integral factorization. The factor congruences give $1<u<v$, $uv=m$ and $\gcd(u,v)=1$. Write $d=\gcd(j,\lambda(m))$ and $d'=\gcd(j+1,\lambda(m-1))$. The same pair gives
$$
 v\mid u^{2d}-1,\qquad m-1\mid u^{d'}-1.
$$
When either exponent parameter is at most $B$, enumerate $u\le\sqrt N$, the parameter $1\le e\le B$, and the relevant divisors. Both positive integers being factored are at most $N^B$. For the sharp lower bound, $u^2<m-1$ rules out the shifted exponents one and two. At exponent three, multiplying $u^3\equiv1\pmod{uv-1}$ by $v$ gives $u^2\equiv v$. Both representatives are below the modulus, so $v=u^2$, contrary to coprimality. [Simultaneous factor congruences](CunninghamJonesJointFactorOrders.lean) · [Earlier complementary modulus identity](CunninghamJonesComplementaryOrders.lean)

The divisor estimate is explicit. For $n,k\ge1$,
$$
 \tau(n)^k\le (k^k)^{2^k} n.
$$
At a prime power $p^a$, one has $(a+1)^k\le p^a$ if $p\ge2^k$. For a smaller prime use $a+1\le k\,2^{\lfloor a/k\rfloor}$ and pay a factor $k^k$. There are at most $2^k$ smaller prime factors. Taking $k=K(B+1)$ gives $\tau(n)^K\le N$ throughout $1\le n\le N^B$ in the stated range. [Uniform divisor estimate](CunninghamJonesUniformDivisors.lean)

## Scope and replay

Jones’s polynomial Conjecture 4.1 uses the prescribed coefficients $2(2^t+1)/3$ for odd $t$ and a prescribed degree range. The individual lower bound applies there whenever $m\ge3$. The density estimate averages over all integer coefficients and gives no density estimate along that sparse parameter sequence. DeepMind asks for infinitely many prime seeds of each exact positive chain length for both signs. Its predicates require the first $k$ terms to be prime and the next term to be nonprime. Those integer infinitude statements and the full polynomial conjecture remain open. [Jones, Conjecture 4.1](https://arxiv.org/pdf/1104.1579#page=7) · [Pinned DeepMind statements](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/4765) · [Open Math Agents step](https://github.com/lefttosolve2/open-math-agents/pull/23162) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind)

Run from the notebook using the pinned Formal Conjectures checkout.

```sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" CunninghamJonesGrowingOrderDensity)
```

Lean 4.33.1 rebuilt and independently kernel-checked all 16 notebook modules in the density theorem’s closure. All 282 transitive Formal Conjectures sources matched the pinned commit byte for byte. The ten named axiom reports in the four new proofs used only `propext`, `Classical.choice` and `Quot.sound`.

Codex assisted with this formalization.
