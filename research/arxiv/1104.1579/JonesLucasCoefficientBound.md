# A Lucas divisor bound for Jones coefficients

For every integer $m\ge 2$ and $1\le j<35$ with $\gcd(j,\varphi(m))=1$, the polynomial $P_{m,j}=m+X+\cdots+X^j$ is reducible over $\mathbb Q$ exactly when $(m,j)=(6,3)$. The exceptional cubic factors as $(X+2)(X^2-X+3)$. Without the coprimality condition, the reducible cubic coefficients are unbounded. For every $k\ge 1$, taking $m=(k+1)(k^2+k+1)$ gives the root $-(k+1)$. [Exact classification and unbounded family](CunninghamJonesSmallDegrees.lean)

## Divisibility for every positive coprime degree

Let $L_0=2,L_1=1,L_{n+2}=L_{n+1}+L_n$. If $m\ge 3$, $j>0$, and $\gcd(j,\varphi(m))=1$, reducibility implies

$$
m-1\mid L_{j+1}-2.
$$

Thus every $m\ge L_{j+1}$ satisfying these hypotheses gives an irreducible polynomial. The finite divisor list for a fixed degree applies to all such constants, with unrestricted prime factors. [Lucas congruence and bound](CunninghamJonesLucasCoefficients.lean)

The complementary resultant forces the two constant terms of a monic integral factorization to be $u,u+1$, with $u\ge2$ and $u(u+1)=m$. The constant-term resultant gives $u^{j+1}=(u+1)^{j+1}=1$ modulo $m-1$. In that ring the elements $a=u+1$ and $b=-u$ have sum $1$ and product $-1$, so $a^n+b^n=L_n$ by the recurrence. Since $\varphi(m)$ is even, $j+1$ is even. Substituting $n=j+1$ gives the divisibility. [Simultaneous factor congruences](CunninghamJonesConsecutiveConstants.lean) · [Previous consecutive-constant result](RoughDegreesAndSmoothNeighbors.md)

## Which divisors survive

Modulo $u+1$, the smaller constant is $-1$. Its signed complementary resultant forces its factor to have odd degree. For each prime $p\mid u+1$ with $p\nmid j$, some prime $q\mid j$ must therefore give $p$ odd multiplicative order modulo $q$. Otherwise the factor-degree theorem makes this same degree even. [Odd-degree and order witnesses](CunninghamJonesLucasOrderSieve.lean) · [Factor-degree theorem](CunninghamJonesCommonOrder.lean)

For each odd $j<35$, the proof enumerates $2\le u\le\lfloor\sqrt{L_{j+1}-2}\rfloor$ and tests $u(u+1)-1\mid L_{j+1}-2$. For every surviving $u>2$, the kernel checks a prime $p\mid u+1$ with $p\nmid j$ and a power $p^k\equiv-1\bmod q$ for every prime $q\mid j$. This eliminates $u>2$. The coefficient-six theorem finishes $u=2$. At $m=2$ the factor constants in absolute value would both exceed one and have product two. [Kernel-checked finite sieve](CunninghamJonesLucasFiniteSieve.lean) · [Coefficient-six theorem](CunninghamJonesFirstParameter.lean)

At degree 35 the tests leave $m=20$. Here $19\mid L_{36}-2=33\,385\,280$, both $4^{36}$ and $5^{36}$ are $1\bmod 19$, and the only prime dividing $u+1=5$ divides the degree. These tests give no factorization verdict there.

## Relation to the source

Jones's Conjecture 4.1 prescribes $t=2\lceil(k+1)/2\rceil+1$, $m=2(2^t+1)/3$, and $j\ge t-k$, and predicts reducibility precisely at $j=t$. The theorem here allows all constants under the coprimality and degree restrictions. The general polynomial conjecture remains open. The pinned DeepMind declarations quantify over primes starting integer chains of each exact positive length. Both infinitude questions remain open. [Jones, §4](https://arxiv.org/pdf/1104.1579#page=7) · [Canonical Lean predicates](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean)

The live and pinned Cunningham source shared the same Git blob. The DeepMind search found the integer-chain statement work. The Open Math Agents search returned no matching coefficient theorem. Of 15,917 Left to Solve entries, three matched the integer-chain declarations. The earlier notebook contribution gives finiteness with a fixed prime cutoff on the constant. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/4770) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind) · [Earlier notebook proof](https://github.com/vincentkoc/solved-conjectures/pull/531)

From the notebook root run the focused replay with the pinned Formal Conjectures checkout in `FC`. Lean 4.33.1 rebuilt all 20 notebook modules and independently kernel-replayed them. All 283 transitive Formal Conjectures source files matched the pinned bytes. The theorem audits use only `propext`, `Classical.choice` and `Quot.sound`. [Replay environment](../../README.md#replay)

```sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" CunninghamJonesSmallDegrees)
```

Codex assisted with the formalization.
