# Which dilations reach the fixed point at the initial gcd?

Fix positive coprime integers $x,y$, let $M=\max(x,y)$, and start Conway's subprime Fibonacci recurrence at $(gx,gy)$ for an integer $g>1$. The following calculation depends only on $(x,y)$. From this pair, repeat the rule
$$
 (a,b)\longmapsto \left(b,\frac{a+b}{\operatorname{minFac}(a+b)}\right)
$$
for $2M$ steps. Let $P$ be the largest least prime factor encountered. The original recurrence reaches $(g,g)$ **if and only if** every prime divisor of $g$ is at least $P$. Whenever it does, it reaches the fixed point by step $2M$. In particular, every prime multiplier $g\ge P$ qualifies. [Pinned DeepMind definition and conjecture](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1207.5099/SubprimeFibonacci.lean)

## Proof

At an auxiliary state $(a,b)$, write $q=\operatorname{minFac}(a+b)$ and $r=\operatorname{minFac}(g)$. The scaled sum $g(a+b)$ is composite. If $q\le r$, division by $q$ gives exactly the scaled next auxiliary state, including when $q=r$. If $r<q$, the next coordinate is $g(a+b)/r$. Divisibility of that coordinate by $g$ would imply $r\mid(a+b)$, contradicting $r<q$. A common divisor of any two consecutive canonical terms divides both previous terms. Thus a failed test excludes all subsequent visits to $(g,g)$.

The auxiliary rule preserves positivity and coprimality. Away from the diagonal its new coordinate is at most $(a+b)/2<\max(a,b)$, and after two steps both coordinates are strictly below the former maximum. A primitive diagonal state must be $(1,1)$, which the auxiliary rule fixes. This gives the $2M$ bound and covers orbits that reach the diagonal early. In the canonical recurrence $(g,g)$ is fixed for $g>1$. Guy, Khovanova and Salazar use descent under repeated division and monotonicity of the gcd in Propositions 2 and 3. Their Table 1 counts final cycle lengths over squares of starting pairs. Here the multiplier varies along one primitive ray and the destination is its initial gcd. [Guy, Khovanova and Salazar, §§3–4](https://arxiv.org/pdf/1207.5099#page=7)

## Exact frequency

Let $Q$ be the product of the primes strictly below $P$. The successful multipliers are exactly those coprime to $Q$. In any $Q$ consecutive integers starting at $a\ge2$, exactly $\varphi(Q)$ succeed. More generally, if $N=kQ+r$ with $0\le r<Q$, the count in $[a,a+N)$ lies between $k\varphi(Q)$ and $k\varphi(Q)+r$. The natural density along the ray is therefore
$$
 \frac{\varphi(Q)}{Q}=\prod_{q<P,\ q\ \mathrm{prime}}(1-1/q)>0.
$$
Every prime $p$ occurs as $P$. At $(1,p-1)$ the auxiliary sums are $p,p$, followed by constant sums of $2$. The corresponding densities tend to zero as the primes grow, by divergence of the sum of reciprocal primes. Thus the infimum of the ray densities is zero. For example, $p=5$ gives precisely the two reduced residue classes modulo $6$, of density $1/3$.

## Source comparison

The namespace `Arxiv.«1207.5099».DilationBasins` uses the pinned `step` and `EventuallyPeriodic` directly. `basin_iff` characterizes an actual visit to the fixed point. `original` gives the source's eventual-periodicity conclusion for every qualifying multiplier. `full_period`, `count_bounds` and `density` count the original canonical trajectories. `realizes_prime` and `arbitrarily_thin` establish sharpness across rays. After a failed test the trajectory may still reach a smaller fixed point or another cycle. The general conjecture for every positive starting pair remains open.

The OMA reduction bounds an orbit conditional on the relative frequencies of prime and odd composite sums. The fixed-point criterion here uses only the starting pair and the multiplier. [OMA reduction](https://github.com/lefttosolve2/open-math-agents/pull/130301) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/7188) · [Primary paper](https://arxiv.org/abs/1207.5099)
