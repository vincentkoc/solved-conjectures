# Coefficients attaining the minimal shifted Jones order

Let $P_{m,j}=m+X+\cdots+X^j$. Write $E(N)$ for the number of coefficients $3\le m\le N$ admitting any positive degree $j$ such that $P_{m,j}$ is reducible over $\mathbb Q$ and $\gcd(j+1,\lambda(m-1))=4$. Here $\lambda$ is the Carmichael function. The value four is the least possible. Then
$$
\lim_{N\to\infty}\frac{E(N)}{N^{1/3}}=1.
$$
In fact, the coefficients $m=u(u^2-u+1)$, $u\ge2$, all count at degree three, with root $-u$. At most $30\lfloor N^{1/5}\rfloor$ coefficients outside this family count at any degree. Thus
$$
\lfloor N^{1/3}\rfloor-1\le E(N)\le\lfloor N^{1/3}\rfloor+30\lfloor N^{1/5}\rfloor.
$$
[Explicit count and asymptotic](CunninghamJonesFourthOrderAsymptotic.lean) · [Cubic witnesses](CunninghamJonesFourthOrderFamily.lean) · [Earlier lower bound on the shifted gcd](JonesGrowingOrderObstructions.md)

## Factor constants and the error term

A nontrivial split gives coprime factor constants $1<u<v$, $uv=m$, with $u^4\equiv1\pmod{uv-1}$. Multiplying by $v^2$ and using $uv\equiv1$ gives $u^2\equiv v^2$. Hence $v^2-kuv-u^2=-k$ for a positive integer $k$. Positive solutions of this signed Pell equation and its opposite sign were classified by Keskin, Ged and Erduvan. For the count we use a direct descent on primitive solutions. The next smaller pair is $(v-ku,u)$ and the sign changes. At the boundary the smaller entry is one and the larger entry is $k+1$ or $k-1$. [Factor congruence](CunninghamJonesFourthOrderFamily.lean) · [Descent](CunninghamJonesFourthOrderOrbits.lean) · [Keskin, Ged and Erduvan](https://dergipark.org.tr/en/pub/gujs/article/1378010)

The forward recurrence is $(u,v)\mapsto(v,kv+u)$. One step from the boundary can contribute on the required sign only when $k=u-1$, giving the cubic family above. After two steps, the coordinates are at least $b^2,b^3$, where $b=\max(1,k-1)$. Each further step doubles the product or more. At depth $r+2$ this gives $(2^{\lfloor r/5\rfloor}b)^5\le m$. Encode the quotient and depth by $2^{\lfloor r/5\rfloor}(2(k-1)+1)$, the residue of $r$ modulo five and the boundary sign. The integer code is at most $3\lfloor N^{1/5}\rfloor$, and there are ten choices for the remaining data. These deeper orbits give necessary conditions for reducibility. [Orbit growth](CunninghamJonesFourthOrderOrbits.lean) · [Counting argument](CunninghamJonesFourthOrderAsymptotic.lean)

## Jones's prescribed coefficients

Write $m_t=2(2^t+1)/3$ for odd $t\ge3$. The cubic family meets at most $3(1+\lfloor\log_2 T\rfloor)$ parameters $t\le T$. More precisely, when $t<t'$ are two intersections with $t\equiv t'\pmod3$, then $t'>2t+1$. Put $x=3u-1$ at an intersection. It satisfies $x^3+6x-11=9\cdot2^{t+1}$. For the second solution write $y=3u'-1$ and $s=2^{(t'-t)/3}$. Comparing the two cubics first gives $sx<y$, then $x<2s$. Hence $2^{t+1}<s^3=2^{t'-t}$. Outside this sparse set of parameters, any degree attaining four must come from a deeper orbit. [Dyadic gap and count](CunninghamJonesDyadicCubicParameters.lean)

Jones’s Conjecture 4.1 prescribes both $m_t$ and a range of degrees. The cube-root asymptotic averages over all integer coefficients. The gap theorem concerns the cubic family along $m_t$. The full polynomial prediction remains open. DeepMind's integer predicates ask for infinitely many prime seeds for each exact positive length under $p\mapsto2p\pm1$, with the next term nonprime. Those infinitude statements remain open. [Jones, Conjecture 4.1](https://arxiv.org/pdf/1104.1579#page=7) · [Pinned integer predicates](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/4765) · [Related Open Math Agents reduction](https://github.com/lefttosolve2/open-math-agents/pull/23162) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind)

## Replay

Run from the notebook with the pinned Lean 4.33.1 checkout.

```sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" CunninghamJonesFourthOrderAsymptotic CunninghamJonesDyadicCubicParameters)
```

Lean 4.33.1 rebuilt and independently kernel-checked all 17 notebook modules in the combined closure. All 282 transitive Formal Conjectures sources matched the pinned commit byte for byte. The nine named axiom reports in the four new proofs used only `propext`, `Classical.choice` and `Quot.sound`.

Codex assisted with this formalization.
