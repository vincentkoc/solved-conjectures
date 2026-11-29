# One missing factorial value in three growing windows

Let $p$ be an odd prime, $h=(p-1)/2$ and $H\ge2$. Take the union of the inclusive intervals
\[
 I(p,H)=[1,H]\ \cup\ [p-1-H,p-1]\ \cup\ [h-H,h+H].
\]
When $2H<h$ these are $4H+2$ distinct indices in $[1,p)$. Write $D(p,H)$ for their number minus the number of distinct factorial residues they produce. For each fixed integer $r\ge1$, take $z=\lfloor p^{1/(3r+4)}\rfloor$ and $H=z^r$. Then
\[
 \lim_{X\to\infty}
 \frac{\#\{p\le X:p\text{ prime},\,D(p,H)=1\}}{\pi(X)}
 =\frac12.
\]
The widths tend to infinity with exponents $r/(3r+4)$ approaching $1/3$. The event agrees with $p\equiv1\bmod4$ outside a set of relative prime density zero. [Explicit widths](Erdos478CentralGrowingWidths.lean) · [ordinary density theorem](Erdos478WilsonMidpointDensity.lean.in)

## The three possible deficits

Let $A=h!\bmod p$. Fix any integer schedule $B(p)\to\infty$, including oscillating schedules. On a single set of primes of ordinary relative density one, for all sufficiently large $p$ and **every** $H$ with $H\ge2$, $2H<h$ and $B(p)^2 H^3\log(2(H+1))\le p$, the deficit has the following values. [Joint law](Erdos478CentralPhaseLaw.lean) · [transfer to ordinary prime counts](Erdos478CentralOneLossCounts.lean)

| Middle factorial | Distinct residues | Deficit |
| --- | ---: | ---: |
| $A\notin\{1,-1\}$ | $4H+1$ | 1 |
| $A=1$ | $4H$ | 2 |
| $A=-1$ | $4H-2$ | 4 |

Wilson's theorem gives $A^2=(-1)^{h+1}$. The first row is exactly the class $1\bmod4$ whenever the phase law holds. The equality $1!\equiv(p-2)!$ supplies one collision throughout the disjoint range. At the three middle indices $h,h+1,h-1$ the values are $A,A/2,-2A$. For $A=1$ the first duplicates $1$. For $A=-1$ all three duplicate values from the ends, respectively $-1,-1/2,2$. The individual densities for the two signs remain undetermined here. [Wilson coordinates](Erdos478MidpointFactorialCoordinates.lean) · [phase representatives](Erdos478CorePhaseRepresentatives.lean) · [Mordell on the half-factorial sign](https://doi.org/10.2307/2312481)

On the **same** good primes the wider bound $B(p)^2 H^2\log(2(H+1))\le p$ also has a conclusion. Put $b_p=\min_{t\ge\lfloor\sqrt p\rfloor}B(t)$. The excess loss $L$ above the indicated row satisfies $b_p L<H$. Since $b_p\to\infty$, the total deficit is at most $4+o(H)$ as the windows grow. At fixed depth, every prime above $(2(H+1))^{9H}$ already has the exact image in the table. At $H=3$ the deficits at $p=19,41,59$ are $4,1,2$. The prime $17$ gives deficit $5$ despite $A=13$ and disjoint windows. [Every-prime cutoff](Erdos478CentralDeterminantHeights.lean) · [adaptive cutoff](Erdos478CentralAdaptiveCutoff.lean)

## Counting the unforced collisions

For the two ends use $j!$ and its reciprocal up to sign. For the middle use $(1\cdot3\cdots(2j-1))/2^j$ and its reciprocal, times a sign and $A$. Taking fourth powers removes these factors. After treating seven representatives separately, the remaining positive reduced fractions are pairwise distinct. Every additional identification forces $p$ to divide a nonzero integer
\[
 \Delta_{xy}=(u_xv_y)^4-(u_yv_x)^4,
 \qquad x=u_x/v_x,\quad y=u_y/v_y .
\]
[Reduced fractions](Erdos478DistinctMidpointMagnitudes.lean) · [collision determinants](Erdos478CentralCollisionDeterminants.lean) · [coverage of the factorial indices](Erdos478CanonicalCentralWindows.lean)

Give a pair of maximum depth $s$ the weight $v_p(|\Delta_{xy}|)/s$. Summing over ordered pairs of depth at most $N$ gives $M(p,N)$, which bounds $L/H$ at every $H\le N$. Factorization gives $\sum_{p\in Q} M(p,N)\log p\le225N^2\log(2(N+1))$ for every finite set of primes $Q$. For $\sqrt X\le p\le X$, the minimum $b_X$ bounds $B(p)$ from below and $b_p$ from above. A common maximum depth bounds the exceptional log-weight by $225X/b_X$ for each of the two exponents. This controls all allowed widths at once. [Valuation budget](Erdos478CentralValuationBudget.lean) · [density-zero estimate](Erdos478CentralPrimeDensity.lean)

## Scope and replay

The pinned target concerns the image of **all** of $[1,p)$ divided by $p$, along all primes. Its proposed limit $1-1/e$ remains open. The notebook previously controlled both end windows jointly and separately constructed large Farey windows with a vanishing relative loss. The midpoint introduces a fourth-root factor, three different exact deficits and an ordinary half-density event. Grebennikov, Sagdeev, Semchankau and Vasilevskii give lower bounds on the full image and on arbitrary long intervals. Historical priority for this three-window law is unestablished. [DeepMind statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/478.lean) · [two-end bound](https://github.com/vincentkoc/solved-conjectures/pull/509) · [Farey windows](LogarithmicFareyEndpoint.md) · [Grebennikov et al.](https://doi.org/10.4171/rmi/1422)

In the pinned Formal Conjectures Lake environment, pass `Erdos478CentralGrowingWidths` to the [notebook replay script](../../../scripts/replay-research). The standalone notebook proves the density-zero exception theorem and transfers the ordinary class count to the one-loss count. For the unconditional half-density theorem, expose the compiled [fixed-progression PNT](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/PrimeNumberTheoremAnd/Wiener.lean), its [LeanArchitect dependency](https://github.com/hanwenzhu/LeanArchitect/tree/0f5bc0209ae02a7fb0cfe7d113d4094542cee221), and the [ordinary class-count adapter](https://github.com/vincentkoc/solved-conjectures/blob/83cccb40517cd06e09d29d5ded1b088093952226/research/arxiv/theta-sum/ThetaNaturalPrimeMeans.lean) to Lean. Compile the supplemental source under its module name `Erdos478WilsonMidpointDensity.lean`. Its theorem `Erdos478.CentralWindows.growing_one_loss_density` has only the parameter $r>0$.

Lean 4.33.1 compiled the 16 notebook modules twice with byte-identical objects. Independent kernel replay covered their 53-module closure. The host audit checked 109 public declarations and 13 signatures or edge cases, including the four numerical examples above. The supplemental theorem compiled twice with byte-identical objects. Its separate replay covered the pinned theta source, 32 notebook modules, 15 external modules and the combined theorem. All audited declarations use only a subset of `propext`, `Classical.choice` and `Quot.sound`.
