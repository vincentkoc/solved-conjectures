# Fixed translate covers at prime orders

Let \(A\) be a uniform \(k\)-subset of \(\mathbb Z/p\mathbb Z\), with \(p\) prime and \(k=\lfloor\sqrt p\rfloor\). For \(0<\rho<1\), let \(t_\rho(p)\) be the least size of a single set of centres \(T\) such that \(\Pr(A+T=\mathbb Z/p\mathbb Z)\ge\rho\). The budget satisfies
\[
  t_\rho(p)=k\log k+O_\rho(k).
\]
More precisely, along the primes,
\[
 \log\frac{\rho}{2(1-\rho)}
 \ \le\ \liminf\left(\frac{t_\rho(p)}k-\log k\right)
 \ \le\ \limsup\left(\frac{t_\rho(p)}k-\log k\right)
 \ \le\ -\log(1-\rho).
\]
The Lean statement gives every strict enlargement of this bracket eventually on the source prime filter. The two endpoints at confidence \(1/2\) are \(-\log 2\) and \(\log 2\). An exact limiting offset at each confidence remains open here. [Prime-filter theorems](Green39PrimeFixedSource.lean) · [Fixed-confidence bracket](Green39PrimeFixedConfidence.lean)

At budget \(\lfloor k(\log k-\log\log k+c)\rfloor\) the best fixed-centre probability over critical finite abelian groups tends to \(\exp(-\exp(-c))\), attained along composite cyclic orders. Every sequence of prescribed prime-order templates within the same budget has success probability tending to zero. This separates the two choices of ambient group. Green 39 permits the centres to depend on the sampled set; its \(100k\) assertion remains open. [Composite witnesses](SECOND-ORDER-FIXED-COVERS.md) · [Prime obstruction](Green39PrimeCompositeSeparation.lean) · [Pinned source](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/39.lean)

## Vacancy moments

Write \(m=|T|\) and \(X=|G\setminus(A+T)|\). For \(2m\le p\) and \(k\le p-m\), put
\[
  \mu=p\binom{p-m}{k}/\binom pk,\qquad C=1+\frac{2(p-m-k)}{k+1}.
\]
The finite theorem proves \(\mathbb EX=\mu\), \(\mathbb EX^2\le\mu(\mu+C)\) and \(\Pr(X=0)(\mu+C)\le C\). The last inequality uses Cauchy–Schwarz on samples with a nonempty vacancy set. [Exact moment counts](Green39VacancyMoments.lean) · [Second moment estimate](Green39PrimeVacancyVariance.lean) · [Cover probability](Green39PrimeCoverChance.lean)

For \(r(d)=|T\cap(T+d)|\), the exact numerator of \(\mathbb EX^2\) is \(p\sum_d\binom{p-2m+r(d)}{k}\). Pollard's 1974 popular-sums theorem bounds \(\sum_d(r(d)-t)_+\) by \((m-t)_+^2\). These are the excesses of the two ramps \(0,\ldots,m-1\) and \(1,\ldots,m\). Expanding a discrete convex function into its nonnegative second differences transfers the bound to the binomial test. A hockey-stick sum bounds the two ramps, and the contribution of disjoint blocks is at most the product of the two one-block avoidance probabilities. The transform induction in the notebook formalizes Pollard's theorem. For earlier second-moment bounds on independent structured coupons in terms of their pair correlations, see Falgas-Ravry, Larsson and Markström, Theorem 3.3. [Structured coupon collectors](https://arxiv.org/pdf/1601.04455#page=10) · [Pollard](https://doi.org/10.1112/jlms/s2-8.3.460) · [Transform](Green39TruncatedConvolution.lean) · [Popular sums](Green39PollardSums.lean) · [Overlap profile](Green39PrimeOverlapProfile.lean) · [Convex comparison](Green39DiscreteConvexTests.lean) · [Binomial profile](Green39PrimeBinomialProfile.lean) · [Pair counts](Green39PairedAvoidanceCounts.lean)

At \(m\le k(\log k+c)\) the mean is at least \(k(\exp(-c)-o(1))\), uniformly in the prime and the template. Also \(C\le(2+o(1))k\). Hence every prescribed template has success probability at most \(2/(2+\exp(-c))+o(1)\). For the other direction, a cyclic interval covers whenever the gap following each sampled point is short enough. The finite interval estimate is \(k\exp[-m(k-1)/(p-1)]\) for the failure probability. Rounding the budget preserves each strict enlargement of the upper constant. [Uniform envelope](Green39PrimeWindowEnvelope.lean) · [Finite correction](Green39PrimeWindowComparison.lean) · [Interval estimate](Green39IntervalWindowCost.lean) · [Interval witness](Green39IntervalWindowWitness.lean)

## Verification and attribution

Lean 4.33.1 independently replayed all 18 new notebook modules and reported the axioms of 28 named theorems. The dependency audit qualified 73 previously replayed modules and 133 reports. Six additional axiom reports accompanied an elaboration against the canonical prime filter, square-root slice, fixed-centre quantifier and original adaptive predicate. All axioms in those reports were standard. The pin audit checked 282 upstream sources and 1,405 object components.

Exact enumeration over primes through 11 checked 795,736 sample–template pairs, 4,878 first and second moment comparisons, and 3,123 finite success bounds. At each tested positive size the enumeration included every template containing zero. A separate overlap enumeration at primes through 13 checked 12,084 truncated sums and 14,962 binomial estimates. The duplicate check included DeepMind, Left to Solve, Open Math Agents and the mathlib issue tracker. Burntgogi's contribution addresses the one-percent adaptive variant. Codex assisted with formalization and verification. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1595) · [One-percent variant](https://github.com/lefttosolve2/open-math-agents/pull/13768) · [Replay instructions](../README.md#replay)
