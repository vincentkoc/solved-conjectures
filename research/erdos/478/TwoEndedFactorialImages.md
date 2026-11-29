# Factorial residues at both ends of the canonical interval

Let $p$ be prime and $1\le H<p-1$. Let $D_p(H)$ count the distinct values of $i!\bmod p$ for $i$ in the union of $[1,H]$ and $[p-1-H,p-1]$. Write $L_p(H)=2H-D_p(H)$ and $\ell(H)=\log(2(H+1))$. Wilson's theorem gives $1!\equiv(p-2)!\pmod p$. When $2H+1<p$, the union contains $2H+1$ indices, and the total number of repetitions is exactly $1+L_p(H)$. [Canonical indices and image](Erdos478CanonicalEndValues.lean) · [forced pair and count](Erdos478SharpEndCutoff.lean)

For each $a>0$, the following conclusions hold simultaneously at all valid depths on a set of primes of relative natural density one.

| Depth condition | Joint image of the two ends |
| --- | --- |
| $H^3\ell(H)^{1+a}\le p$ | $D_p(H)=2H$ |
| $H^2\ell(H)^{1+2a}\le p$ | $0\le L_p(H)<H/\ell(H)^a$ |

The density is relative to the number $\pi(X)$ of primes through $X$. Each row has a density-zero exceptional set, so their union also has density zero. In the second row, the fraction of the $2H$ available values that is missing tends to zero as $H$ grows. [Logarithmic cutoffs](Erdos478LogarithmicEndDepth.lean) · [density and both inequalities](Erdos478CriticalEndImages.lean)

There is also an every-prime cutoff. If $p>(H!)^2+1$, then $D_p(H)=2H$. The strict inequality matters at $H=4$, $p=577=(4!)^2+1$. Here $4!\equiv572!\equiv24\pmod{577}$ gives a second repetition and $D_{577}(4)=7$. [Exact cutoff](Erdos478CanonicalEndValues.lean) · [kernel-checked example](Erdos478SharpEndCutoff.lean)

## Charging collisions to integer determinants

Use the $H$ integers $i!$, $1\le i\le H$, for the left interval. After removing its repeated value $1$, Wilson reflection represents the right interval by $-1$ and $(-1)^{j+1}/j!$ for $2\le j\le H$. All $2H$ rational numbers are distinct. Write each as $a_x/b_x$, using $b_x>0$, and assign depth $i$ to $i!$, depth one to $-1$ and depth $j$ to the signed reciprocal of $j!$. For distinct labels $x,y$ put $\Delta_{xy}=a_x b_y-a_y b_x$ and $r_{xy}=\max(\operatorname{depth}x,\operatorname{depth}y)$. A collision modulo $p$ forces $p\mid\Delta_{xy}$, where
\[
  0<|\Delta_{xy}|\le(r_{xy}!)^2+1\le (2r_{xy})^{2r_{xy}} .
\]
[Distinct labels](Erdos478FactorialEndCoordinates.lean) · [determinant bounds](Erdos478FactorialEndDeterminants.lean) · [Wilson identity on the actual indices](Erdos478CanonicalEndValues.lean)

For a cutoff $N\ge1$, sum $v_p(|\Delta_{xy}|)/r_{xy}$ over the ordered pairs of distinct labels of depth at most $N$ and call the sum $M(p,N)$. Every excess repetition at depth $H\le N$ contributes at least $1/H$. For any finite set $Q$ of primes,
\[
  \frac{L_p(H)}{H}\le M(p,N),\qquad
  \sum_{p\in Q} M(p,N)\log p\le 8N^2\log(2N).
\]
Indeed, the prime valuations of a single determinant cost at most its logarithm. Division by its actual radius leaves at most $2\log(2N)$ per pair. There are fewer than $4N^2$ ordered pairs and the same sum controls every smaller depth. [Image loss](Erdos478EndPairLoss.lean) · [valuation budget](Erdos478EndValuationBudget.lean)

For $0\le u\le1$, $b\ge0$ and $t=2u+b>0$, the number of primes $p\le X$ for which **some** valid $H\le p^u$ has $p^bL_p(H)\ge H$ is at most $(2+16/t)X^t$ at every integer $X\ge2$. The proof counts the primes below $X^t$ trivially and uses the logarithmic budget above $X^t$. Thus the exceptions have relative density zero when $t<1$. [Finite prime bound](Erdos478EndPowerCount.lean) · [relative density](Erdos478EndDepthRanges.lean) · [general cutoffs](Erdos478EndPrimeCount.lean)

## Growing global deficits at the same primes

Prescribe a positive modulus $m$ and stage exponents $0<v_n<1/3$, $u_n\ge0$, $b_n>0$, $2u_n+b_n<1$. There are strictly increasing primes $p_n\equiv1\bmod m$ with the following properties at stage $n$.

- At least $\binom{n+2}{2}-1$ nonzero classes are missing from the whole canonical factorial image.
- For each $2\le k\le n+1$, exactly $k$ positive upper endpoints below $p_n$ give a factorial collision of length $k$.
- Every valid $H\le p_n^{v_n}$ has $D_{p_n}(H)=2H$. Every valid $H\le p_n^{u_n}$ has $p_n^{b_n}L_{p_n}(H)<H$.

The power bound permits deletion of both exceptional sets from the earlier saturated-gap witnesses. In an interval $(X^\alpha,X]$ with fixed $0<\alpha<1$, the surviving primes still number at least $X^\alpha$ for all sufficiently large integer $X$ at each fixed stage. The proof gives no size estimate for the $n$th selected prime. [Earlier witnesses](RationalFactorialStarts.md) · [retaining primes](Erdos478RetainedEndPrimes.lean) · [joint sequence](Erdos478GrowingTwoEndedImages.lean)

## Scope, sources and verification

DeepMind asks for $|A_p|/p\to1-1/e$ along all primes, where $A_p$ uses every $1\le i<p$. The two-ended image is a subset of that exact $A_p$. The limit remains open. Grebennikov, Sagdeev, Semchankau and Vasilevskii give all-prime lower bounds for the whole image and for long intervals. Klurman and Munsch study average global deficits and interval bounds. Andrejić and Tatarević study when $2!,\ldots,(p-1)!$ are all distinct. The results here concern the union of two prescribed short intervals at the same prime. The earlier notebook treated individual windows and injective prefixes. Historical priority for the two-ended estimates is unestablished. [Pinned statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/478.lean) · [Grebennikov et al.](https://doi.org/10.4171/rmi/1422) · [Klurman and Munsch](https://doi.org/10.5802/jtnb.974) · [Andrejić and Tatarević](https://arxiv.org/abs/1603.04086) · [all-start comparison](UniformFactorialWindowImages.md)

The DeepMind issue and PR concern the problem statement. Left to Solve lists the target as research-open. Live Open Math Agents searches for the exact declaration and for factorial Wilson windows returned no matching proof. [Issue](https://github.com/google-deepmind/formal-conjectures/issues/750) · [statement PR](https://github.com/google-deepmind/formal-conjectures/pull/4078) · [Left to Solve](https://www.lefttosolve.com/p/Erdos478.erdos_478) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents)

An independent arithmetic check compared 5,194 prime-depth cases at 221 odd primes below 1,400, including 1,823 cases of excess loss. It checked the 15,390 ordered equal-value pairs against the determinant test, every relative-loss inequality, and all 24 valuation budgets through depth 24. From the pinned Lean 4.33.1 Lake environment, pass `Erdos478GrowingTwoEndedImages` to the [notebook replay runner](../../../scripts/replay-research). The closure comprises 64 notebook modules, including 13 introduced here.

The independent replay checked every module in that closure. All 13 new proof objects matched the separate strict development build byte for byte. The axiom audit covered all 79 new public declarations. Seven use no axioms, and the others use subsets of `propext`, `Classical.choice` and `Quot.sound`. Seventeen comparisons checked the pinned full-image statement, the domain, the forced repetition, overlapping and disjoint ends, the sharp cutoff, both density specializations and a growing global-deficit sequence.
