# Jones irreducibility through superlogarithmic degrees

For odd $t\ge3$ and $j\ge1$, put $P_{t,j}(x)=2(2^t+1)/3+x+\cdots+x^j$. Write $N(J,T)$ for the number of pairs $(j,t)$ with $j\le J$, $t\le T$ and $P_{t,j}$ reducible over $\mathbb Q$. For each positive integer $n$, all sufficiently large $T$ satisfy
\[
  N(J,T)^n\le T\qquad
  \text{whenever }4096nJ\le L(1+\lfloor\log_2(L+2)\rfloor),\quad L=\lfloor\log_2T\rfloor.
\]
The same bound holds if each parameter uses its own cutoff. In particular, for each fixed $A,n>0$ the number of reducible pairs through $J=A\lfloor\log_2T\rfloor$ has $n$th power at most $T$ eventually. There are no coprimality conditions on $j$ or the constant term. [Height bound](CunninghamJonesSuperlogarithmicWindow.lean) · [Moving cutoff and every fixed multiple](CunninghamJonesSuperlogarithmicDegrees.lean) · [Prior logarithmic bound](CunninghamJonesMovingDegreeCutoff.lean)

## Count the local factors

The limiting trinomial is $H_j=3x^{j+1}-x-2$. At each root in $\overline{\mathbb Q}_2$ one can test which factor of $P_{t,j}$ has large value in the dyadic norm. Conjugate roots give the same answer because a $\mathbb Q_2$-automorphism preserves the spectral norm. If $H_j$ has $r_j$ distinct irreducible factors over $\mathbb Q_2$, there are at most $2^{r_j}$ possible subsets. Grouping parameters by these subsets gives
\[
 N(j,T)-N(j-1,T)\le64(j+2)^3+8(L+1)(j+1)(j+2)2^{r_j}.
\]
[Conjugacy](CunninghamJonesDyadicConjugacy.lean) · [Counting argument](CunninghamJonesConjugateMaskPacking.lean)

The sum of the local factor degrees is at most $j+1$. Their coefficients are 2-adic integers. There are at most $2^K$ coefficient patterns modulo 2 for factors of degree less than $K$. If $m$ factors share one pattern, 2 divides each mixed resultant. Multiplicativity of the resultant and the product rule for $H_j'$ imply $2^{m(m-1)}\mid\operatorname{Res}(H_j,H_j')$. The exponent counts ordered pairs. [Local integrality](CunninghamJonesIntegralLocalFactors.lean) · [Resultant powers over a domain](CunninghamJonesResultantClusters.lean) · [Comparison to the integer discriminant](CunninghamJonesLocalDiscriminant.lean)

Write $e_j$ for the certified precision, with $v_2(\operatorname{Res}(H_j,H_j'))<e_j\le16(j+2)(1+\lfloor\log_2(j+2)\rfloor)$. Each pattern occurs at most $\lfloor\sqrt{e_j}\rfloor+1$ times. The remaining factors have degree at least $K$, so
\[
 K r_j\le j+1+K2^K(\lfloor\sqrt{e_j}\rfloor+1).
\]
Taking $K=\lfloor(1+\lfloor\log_2(j+2)\rfloor)/8\rfloor$ gives $(1+\lfloor\log_2(j+2)\rfloor)r_j\le32(j+2)$ for all sufficiently large $j$. The uniform estimate on $N(J,T)$ follows by summing the parameter counts and absorbing powers of $\log T$. [Degree and collision budget](CunninghamJonesLocalFactorCollisions.lean) · [Factor count](CunninghamJonesLocalFactorGrowth.lean) · [Uniform exponent budget](CunninghamJonesSuperlogarithmicBudget.lean)

Jones’s polynomial conjecture asks for the full list of reducible degrees at each parameter. The pinned DeepMind declarations ask for infinitely many prime seeds giving exact integer-chain lengths. Both questions remain open. [Jones, §4](https://arxiv.org/pdf/1104.1579#page=7) · [Pinned declarations](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean)

Independent arithmetic verified 126 integral factor clusters and 2,016 ordered mixed resultants, including 14 examples attaining the exponent exactly. Ninety Jones trinomials passed the discriminant bound. At the 45 odd degrees, the square-free reduction modulo 2 gave 250 local factors in total.

Lean 4.33.1 rebuilt and independently kernel-replayed 38 notebook modules, including the previous logarithmic-window endpoint. All 147 axiom reports, covering 54 named declarations, used at most `propext`, `Classical.choice` and `Quot.sound`. Three reports were axiom-free. All 282 recursively compiler-resolved Formal Conjectures sources matched their pinned Git blobs.

The live DeepMind Cunningham file matched the pinned integer-chain declarations. Searches of DeepMind and Open Math Agents found the original formalization and integer-chain reductions. The six related Left to Solve records covered three OEIS sequences and three nested integer-chain statements. Nearby personal results concern prime-power coefficients or the initial logarithmic window. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind) · [Prime-power coefficient family](https://github.com/vincentkoc/solved-conjectures/pull/235) · [Logarithmic window](LogarithmicJonesDegrees.md)

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" CunninghamJonesSuperlogarithmicDegrees CunninghamJonesMovingDegreeCutoff)
~~~

Codex assisted with the formalization.
