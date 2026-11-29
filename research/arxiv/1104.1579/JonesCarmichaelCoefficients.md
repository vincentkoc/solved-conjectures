# Reducible Jones coefficients at small Carmichael gcd

Let $P_{m,j}(X)=m+X+\cdots+X^j$ and let $\lambda(m)$ be the exponent of the units modulo $m$. Among $3\le m\le N$, at most
$$
\lfloor\sqrt N\rfloor+4\lfloor\sqrt[3]N\rfloor
$$
coefficients admit **any** positive degree $j$ with $\gcd(j,\lambda(m))\mid 2$ for which $P_{m,j}$ is reducible over $\mathbb Q$. The union over these degrees has natural density zero in the coefficients. At the prescribed Jones parameter $t=15$, reducibility at any positive degree forces $j\equiv15\pmod{80}$. The degree $15$ has the root $-2$. [Uniform count and density](CunninghamJonesVietaCoefficientCount.lean) · [Degree obstruction and witnesses](CunninghamJonesVietaDegrees.lean)

## Factor constants

Write $m=uv$ for the positive constants of two nonconstant monic integral factors, ordered with $1<u\le v$. The signed residue $(-1)^{\deg A}u$ has $j$th power one modulo $v$. Its order divides both $j$ and $\lambda(v)$, and $\lambda(v)\mid\lambda(m)$. Under the common-divisor hypothesis its square is one. Interchanging factors gives
$$
u^2\equiv1\pmod v,\qquad v^2\equiv1\pmod u.
$$
Both constants also have $(j+1)$st power one modulo $m-1$. This argument extends the earlier restriction to consecutive factor constants in degrees coprime to $\varphi(m)$. The reducible quartic at $m=12$ enters the larger degree class since $\gcd(4,\lambda(12))=2$ and $\gcd(4,\varphi(12))=4$. Allowing gcd three breaks the reciprocal quadratic test. At $m=21$, the cubic has root $-3$ and its only nontrivial constant pair $(3,7)$ fails $3^2\equiv1\pmod7$. [Signed resultants](JonesComplementaryOrders.md) · [Carmichael split](CunninghamJonesCarmichaelSplit.lean) · [Quartic factorization](QuarticSexticShifts.md)

The congruences force $\gcd(u,v)=1$ and $uv\mid u^2+v^2-1$. Thus $u^2+v^2=kuv+1$ for some $k\ge2$. Chan, Choi and Lam classified this conic in Theorem 4. Its ordered positive solutions are obtained from $(1,k)$ by $(u,v)\mapsto(v,kv-u)$. For the descent, $w=ku-v$ satisfies $wv=u^2-1$. When $1<u\le v$, this gives $0<w<u$ and the smaller solution $(w,u)$. [Chan, Choi and Lam](https://www.sfu.ca/~schoia/paper/Divisibility.pdf) · [Lean descent and orbit estimates](CunninghamJonesVietaOrbits.lean)

For $k=2$, the products are consecutive products $u(u+1)$, giving at most $\lfloor\sqrt N\rfloor$ possibilities. For $k\ge3$, start at the first nontrivial pair $(k,k^2-1)$ and count $r$ further steps. Each step at least quadruples the product. In particular $((k-1)2^{\lfloor r/2\rfloor})^3\le m$. Encode $(k,r)$ by the positive integer $2^{\lfloor r/2\rfloor}(2(k-3)+1)$ and the parity of $r$. Its odd part recovers $k$, and its exponent of two recovers $\lfloor r/2\rfloor$. The integer is at most $2\lfloor\sqrt[3]N\rfloor$. This gives the second term in the bound. A direct enumeration through $N=10{,}000$ found 98 consecutive pairs and 25 other pairs, with 121 distinct products in total. These products satisfy necessary conditions for reducibility. [Counting proof](CunninghamJonesVietaCoefficientCount.lean)

## Prescribed Jones parameters

Write $q=(2^t+1)/3$ for odd $t\ge3$, so Jones prescribes $m=2q$. Let $p$ be the least prime factor of $q$. If $q<p((2p)^2-1)$, every reducible degree satisfying the Carmichael condition forces $2q=u(u+1)$. Indeed $k$ divides every orbit product, and reducing the conic modulo four at a product $2q$ forces $k$ even. If $k>2$, then $k/2$ is a divisor of $q$ at least $p$. The first nontrivial orbit product is already $k(k^2-1)>2q$. Consecutive factors give $3(2u+1)^2=2^{t+3}+11$, so two such exceptional parameters $t<t'$ satisfy $2t<t'$. [Prescribed-parameter theorem](CunninghamJonesVietaParameters.lean) · [Earlier dyadic gap](ExceptionalJonesParameters.md)

At $t=15$ the coefficient is $21{,}846$. The possible smaller factor constants are $2,3,6,11,22,33,66$. For each, the order modulo $21{,}845$ is divisible by 16. Its square modulo the complementary constant has order divisible by 5. Thus $16\mid j+1$ and $5\mid j$, giving the residue class above without a Carmichael or roughness hypothesis. As $5\mid\lambda(21{,}846)$, every degree in the enlarged Carmichael class gives an irreducible polynomial here. Other degrees congruent to 15 modulo 80 remain candidates. [Finite order certificates](CunninghamJonesVietaDegrees.lean)

## Scope and replay

Jones’s polynomial Conjecture 4.1 asks for reducibility exactly at $j=t$ in a prescribed degree range. The pinned DeepMind declarations ask for infinitely many prime seeds of each exact positive length under $p\mapsto2p+1$ and $p\mapsto2p-1$, and require the next term to be nonprime. Both integer infinitude statements and the full polynomial conjecture remain open. The pinned and live statement files have the same Git blob. DeepMind and Open Math Agents issue and PR searches and the Left to Solve records returned the original statement and integer-chain reduction steps. [Jones, Conjecture 4.1](https://arxiv.org/pdf/1104.1579#page=7) · [Pinned declarations](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/4765) · [Open Math Agents step](https://github.com/lefttosolve2/open-math-agents/pull/23162) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind)

Run the two targets in the pinned Lake environment. From the notebook checkout, set the runner path before changing directory. [Notebook replay instructions](../../README.md#replay)

```sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" CunninghamJonesVietaDegrees CunninghamJonesVietaParameters)
```

Lean 4.33.1 rebuilt and independently kernel-checked all 15 notebook modules in the combined closure. The 282 transitive Formal Conjectures sources matched the pinned commit byte for byte. All 19 named axiom reports in the five new proof files used only `propext`, `Classical.choice` and `Quot.sound`.

Codex assisted with this formalization.
