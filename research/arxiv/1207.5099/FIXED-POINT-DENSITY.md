# Fixed points on a density-one set of multipliers

Fix a positive integer $M$. For a set of positive integers $g$ of natural density one, **every** starting pair $(gx,gy)$ with $1\le x,y\le M$ reaches a fixed point $(t,t)$, $t>1$, of Conway's subprime Fibonacci recurrence. The same multiplier works for the entire box. The terminal value may depend on the ray and may be smaller than the initial gcd. The earlier primitive-ray criterion decides exactly when the terminal value equals that initial gcd. [Original recurrence and periodicity conjecture](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1207.5099/SubprimeFibonacci.lean) · [Initial-gcd criterion](https://github.com/vincentkoc/solved-conjectures/pull/1002)

Let $E(M,X)$ count positive $g\le X$ for which at least one ray in the box fails to reach such a fixed point. For each $0\le a<1-\log 2$ the independent Lean estimate gives
$$
 E(M,X)\log\log X\le C_a X
 \qquad \bigl(M\le \exp((\log X)^a)\bigr)
$$
uniformly for all sufficiently large $X$. Thus $E(M(X),X)/X\to0$ for each sequence of admissible boxes. This counts scalar multipliers. The eventual periodicity of every positive starting pair remains open. [Finite exceptional count, density limits and pinned type comparison](SubprimeSimultaneousFixedPoints.lean)

## A factor that survives the descent

Write $g=bh$ with $b>0$, $h>1$. If the least prime factor of $h$ is at least $2bM$, start the auxiliary operation $(u,v)\mapsto(v,(u+v)/P^-(u+v))$ at $(bx,by)$. Both entries stay positive and at most $bM$. Each auxiliary least prime factor is at most $2bM$, so every original step is the corresponding auxiliary step scaled by $h$. Off the diagonal, the maximum strictly decreases after two auxiliary steps. Consequently the original trajectory reaches $(t,t)$ with $h\mid t$ in at most $2bM$ steps. Every such diagonal is fixed. Guy, Khovanova and Salazar give the descent and gcd observations in Propositions 2 and 3, and report final-cycle data over squares of starts in Table 1. [Rough-factor criterion](SubprimeRoughFactor.lean) · [Original paper](https://arxiv.org/pdf/1207.5099#page=7)

Set $T=2M$ and inspect the prime factors of $g$ in increasing order with repetition. Before appending each prime $p$, write $b$ for the preceding product. In the absence of a successful split one has $p<Tb$, so $Tbp\le(Tb)^2$. Iterating from $b=1$ gives $Tg\le T^{2^{\Omega(g)}}$. This bounds every failure by a condition on $g$ alone. [Factor obstruction](SubprimeFactorGapObstruction.lean)

## Counting the obstruction

For any $u>1$, at most $O_u(X/\log\log X)$ positive integers $g\le X$ have $\Omega(g)\ge u\log\log X$. Here $\Omega$ includes repeated primes. To verify the estimate in Lean, count distinct factors through $\sqrt X$ by their centered second moment. The elementary Mertens product estimate gives their mean at most $\log\log X+O(1)$, with leading coefficient one. At most one further distinct prime can divide $g$. If $R(g)$ counts its square divisors, stripping off prime squares gives $\Omega(g)\le\omega(g)+2R(g)$ and $\sum_{g\le X}R(g)\le X\sum_{d\ge1}d^{-2}$. Chebyshev's inequality and the first-moment bound control both contributions. [Repeated factors](SubprimeRepeatedFactors.lean) · [Truncated distinct factors](SubprimeTruncatedFactors.lean) · [Upper tail](SubprimeTotalFactorTail.lean)

Choose $u>1$ with $a+u\log 2<1$. For $\sqrt X<g\le X$ below the upper tail, $(\log(2M))2^{\Omega(g)}<(\log X)/2$ eventually, contradicting the failure condition. The at most $\sqrt X$ smaller multipliers fit within the error term. [Growth estimate](SubprimeGrowingBox.lean)

## A stronger bound from Saias

For $g>1$ put $F(g)=\max_{d\mid g,\,d>1}dP^-(d)$ and set $F(1)=1$. A failed box has $F(g)\le 2Mg$. In fact, a divisor with $dP^-(d)\ge 2Mg$ gives the successful split $h=d$, $b=g/d$ when $d>1$. Thus $E(M,X)\le D(X,2M)$, where $D(X,T)$ counts the $g\le X$ with $F(g)\le Tg$. This finite inclusion and the implication from a bound on $D$ are kernel-checked. [Exact divisibility criterion and counting transfer](SubprimeDenseDivisorTransfer.lean)

Saias proved $D(X,T)\ll X\log T/\log X$ uniformly for $2\le T\le X$. His theorem therefore gives $E(M,X)\ll X\log(2M)/\log X$ on that range, and density one throughout $\log(2M)=o(\log X)$. The Lean declaration `saias_transfer` takes Saias's upper estimate as an explicit input. The independent estimate above is proved without that input. [Saias, *Entiers à diviseurs denses 1*](https://www.sciencedirect.com/science/article/pii/S0022314X97920576) · [Saias's definition of $F$ and $D$](https://matwbn.icm.edu.pl/ksiazki/aa/aa83/aa8333.pdf#page=1)

## Formal verification

All the local declarations are in `Arxiv.«1207.5099».RayFixedPoints`. `fixed_box_density` gives the fixed-box density statement, `fixed_point_density` gives the varying-box statement and `box_periodic` exports the pinned period predicate on every qualifying ray. The existing OMA reduction assumes conditions on the frequency of prime and odd composite sums along an orbit. [OMA reduction](https://github.com/lefttosolve2/open-math-agents/pull/130301)

Independent Lean 4.33.1 replay rebuilt 22 modules and checked every object. All 53 named axiom reports, including 20 from these eight modules, use only `propext`, `Classical.choice` and `Quot.sound`. From the notebook root set `runner="$PWD/scripts/replay-research"` and run the following command in the pinned Lake environment.

```sh
(cd "$FC" && lake env python3 "$runner" SubprimeDenseDivisorTransfer)
```
