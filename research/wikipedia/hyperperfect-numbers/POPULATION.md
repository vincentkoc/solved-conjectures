# Counting hyperperfect numbers over all indices

Let $H(X)$ count the integers $1\le n\le X$ which are $k$-hyperperfect for at least one positive integer $k$. Each $n$ is counted once. Write $u=\log\log X$. For all sufficiently large integers $X$,
$$
H(X)\le 3X\exp(-u\log u/1600).
$$
The finite theorem assumes $u\ge200$ and $\log u\ge51200$. For every fixed real $A$, the product $H(X)(\log X)^A$ is eventually at most $3X$. Moreover, for each real $\beta\ge0$, the sum of $(\log n)^\beta/n$ over all hyperperfect integers converges. [Population estimate](HyperperfectLogarithmicPopulation.lean) · [Original set and logarithmic powers](HyperperfectLogPowers.lean) · [Reciprocal moments](HyperperfectReciprocalMoments.lean)

## Relation to the conjecture

The pinned definition requires $k>0$, $n>1$ and $n=1+k(\sigma(n)-n-1)$. The conjecture asks whether infinitely many $n$ realize some $k\ge2$. The theorem `original_count` applies to exactly that set restricted to $1\le n\le X$. The upper bound and convergence results leave its infinitude open. [Pinned DeepMind declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/HyperperfectNumber.lean)

Minoli and Bear introduced hyperperfect numbers. Minoli and te Riele studied their arithmetic constructions. A related formal reduction by 4399-png solves a completion equation at a fixed index and cofactor. The count here eliminates the index and bounds all possible prime completions of each cofactor at once. Existing infinitude reductions transfer prime patterns to hyperperfect numbers. [Minoli](https://doi.org/10.1080/00150517.1981.12430116) · [te Riele](https://ir.cwi.nl/pub/2569/2569D.pdf) · [Fixed-index completion](https://github.com/lefttosolve2/open-math-agents/pull/147330) · [Infinitude reduction](https://github.com/lefttosolve2/open-math-agents/pull/36634)

Davenport’s theorem on the continuous limiting distribution of $\sigma(n)/n$ already implies qualitative density zero. Indeed $\sigma(n)/n=1+1/k+(1-1/k)/n$ at every hyperperfect integer. The values approach the closed countable set $\{1\}\cup\{1+1/k:k\ge1\}$, which has measure zero for a continuous distribution. The argument below gives a quantitative upper bound by elementary divisor counting and Rankin’s bound for smooth numbers. [Jennings, Pollack and Thompson on Davenport’s theorem](https://arxiv.org/abs/1306.0537)

## Proof

Suppose $n=mp$ with $p$ prime, $p\nmid m$ and $m>1$. Put $b=\sigma(m)-m$ and $t=\sigma(m)-1$. Multiplicativity gives $mp=1+k(bp+t)$, whence
$$
(bp+t)\mid mt+b=(m+1)\sigma(m)-2m.
$$
Since $b>0$, distinct $p$ yield distinct positive divisors. Thus there are at most $\tau(mt+b)$ completions for this $m$, uniformly over $k$, and $0<mt+b\le m^4$. [Divisor injection](HyperperfectCofactorDivisors.lean) · [Counting simple prime factors](HyperperfectLargePrimePopulation.lean)

For a cutoff $Y$, count integers with a prime square $p^2\mid n$, $p>Y$, by the upper bound $X/Y$. A simple prime factor $p>Y$ leaves $m\le X/Y$. All other candidates have every prime factor at most $Y$. The explicit notebook divisor bound and a Rankin weight for the smooth part control these three contributions. In the finite Euler product the estimate $e^t\le1+t e^L$ for $0\le t\le L$ bounds the additional cost using $\sum_{p<Y}\log(p)/p\le2\log Y$. [Finite count](HyperperfectFinitePopulation.lean) · [Uniform divisor bound](../../arxiv/1104.1579/CunninghamJonesUniformDivisors.lean) · [Tilted product](HyperperfectTiltedEulerProduct.lean) · [Rankin bound](../grimm/GrimmSmoothRankin.lean)

Take $K=\lfloor u/100\rfloor$, $v=(\log X)/K$ and $Y=\lceil e^v\rceil$. The divisor bound at exponent $2K$ controls the large-prime terms. A Rankin parameter $1-L/(2v)$ with $L=(\log u)/2$ gives the stated decay for the smooth part. Summing the fixed logarithmic power bounds over dyadic intervals gives the reciprocal moments. [Scale](HyperperfectSieveScale.lean) · [Parameter inequalities](HyperperfectLogBalance.lean)

## Replay

Independent Lean 4.33.1 replay rebuilt the pinned canonical hosts, the signed notebook dependencies and the eleven proof modules in this directory. The replay checked 22 objects and matched 49 named axiom reports, including 24 in the eleven local modules. All verified axiom reports use a subset of `propext`, `Classical.choice` and `Quot.sound`. The declarations are in `HyperperfectNumber.Population`. Run the [notebook replay command](../../../scripts/replay-research) on `HyperperfectReciprocalMoments`.
