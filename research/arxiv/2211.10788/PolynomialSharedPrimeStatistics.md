# Prime divisors missing from upper Hosoya values

Put $U_j=2F_j+F_{j+2}$. For a polynomial $f\in\mathbb Z[X]$, let $T(n)$ count the distinct prime divisors of $|f(n)|$, and let $M_{r,d}(n)$ count those that do not divide $U_{r+dn}$. Both counts are zero when $f(n)=0$, the convention for Lean's finite set of prime factors. All statements below use a fixed positive stride $d$. [Pinned definition and prime-values question](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean)

**An unconditional Gaussian law for the index.** Take $f(X)=X$ and choose any offset $r_N\ge0$ for each sample $1\le n\le N$. For every real $a<b$, the proportion of the sample satisfying

$$
 a\le\frac{M_{r_N,d}(n)-\log\log N}{\sqrt{\log\log N}}\le b
$$

tends to $(2\pi)^{-1/2}\int_a^b e^{-t^2/2}\,dt$. The offset is common to the sample and may grow arbitrarily with $N$. The proof takes the ordinary Erdős–Kac characteristic-function limit and bounds the effect of removing all factors shared with the Hosoya value. [Gaussian law](HosoyaMissingErdosKac.lean.in) · [Characteristic-function estimate](HosoyaPolynomialCharacteristicTransfer.lean) · [HeRunming's ordinary Erdős–Kac proof](https://github.com/HeRunming/erdos-kac-lean/blob/60a2004452b6610ea69302b31bf66bd8365ff60e/ErdosKac/Proof.lean)

**Uniform bound for every nonzero polynomial.** There is a constant $C(f,d)$ such that for all $r\ge0$ and $X\ge2$,

$$
 \sum_{0\le n<X}\bigl(T(n)-M_{r,d}(n)\bigr)\le C(f,d)X.
$$

Two consequences describe the factors left after removing the common ones.

- If $f$ is nonconstant, then for every $\varepsilon>0$ the proportion of $n<X$ with $M_{r,d}(n)<(1-\varepsilon)T(n)$ tends to zero uniformly in $r$. This strengthens the earlier result for a fixed number of missing divisors. [Shared-prime mean](HosoyaPolynomialSharedPrimeMean.lean) · [Relative proportion](HosoyaPolynomialMissingFraction.lean) · [Earlier fixed-count result](PolynomialIndexFactorObstruction.md)
- For any centering $a_X$, scale $b_X\to+\infty$, offset $r_X$ and continuous $G$, the empirical distribution function of $(T-a_X)/b_X$ converges pointwise to $G$ if and only if that of $(M_{r_X,d}-a_X)/b_X$ does. The concrete Gaussian theorem above supplies the ordinary limit for $f(X)=X$. [Finite-sample inequalities](HosoyaPolynomialDistributionBounds.lean) · [Transfer in both directions](HosoyaPolynomialDistributionTransfer.lean)

## Why the shared factors have bounded mean

Fix a large prime $p$ above $|\operatorname{lc}(f)|$ and let $z(p)$ be its Fibonacci rank of apparition. There are at most $\deg f$ root classes modulo $p$. In one such class, two indices $i\le j$ with $p\mid U_{r+di},U_{r+dj}$ satisfy $j-i=pt$. The recurrence gives $p\mid F_{dpt}$. Removing the factor $p$ from the index by Frobenius gives $z(p)\mid dt$ for $p\ne5$. Hence every $dn$ in the class has the same remainder modulo $p z(p)$. Its quotient determines $n$, giving at most $dX/(p z(p))+1$ indices in the class. This argument also covers $p\mid d$. [Rank and injectivity](HosoyaPolynomialRankOverlap.lean) · [Polynomial root count](HosoyaPolynomialJointResidues.lean)

Sum this bound up to $X$ using the convergent reciprocal-rank tail. The accumulated integer-rounding terms cost $O_f(X)$. For $p>X$, a nonzero $|f(n)|$ is at most $X^{O_f(1)}$, so it has only $O_f(1)$ such distinct prime divisors. The finitely many small primes contribute a bounded amount per index as well. Markov's inequality then controls the distributional error on every growing scale. [Reciprocal-rank bound](HosoyaReciprocalRankTail.lean) · [Large divisors](HosoyaPolynomialLargeDivisors.lean)

Mastrostefano and Sanna study the density of a prescribed gcd for recurrences and polynomials splitting over the rationals. Here the polynomial may be irreducible, and the uniform estimate concerns the number of distinct shared factors. Ching et al. ask whether infinitely many primes occur as whole values of $U_j$. That question remains open. [Mastrostefano–Sanna](https://arxiv.org/abs/1805.05114) · [Ching et al., Section 5, Question 1](https://arxiv.org/abs/2211.10788)

## Replay

Use the notebook environment for DeepMind `f606af160664c5a10952e9a957b100a1cd45bbeb`, Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Set `proof` to the original Apache-2.0 `ErdosKac/Proof.lean` at commit `60a2004452b6610ea69302b31bf66bd8365ff60e`. The runner checks its SHA-256 digest, adapts three derivative steps, two finite-product API names and a finite-indicator comparison, and kernel-replays the adapted proof and the notebook modules. It uses the ordinary characteristic-function and continuity theorems from that source. [Original source](https://github.com/HeRunming/erdos-kac-lean/blob/60a2004452b6610ea69302b31bf66bd8365ff60e/ErdosKac/Proof.lean) · [Replay driver](replay-hosoya-erdos-kac)

```sh
# From the notebook root. FC points to the pinned Formal Conjectures checkout.
driver="$PWD/research/arxiv/2211.10788/replay-hosoya-erdos-kac"
(cd "$FC" && lake env python3 "$driver" "$proof")
```

The live file and pinned file had the same Git blob. DeepMind issue 8155 and its statement PR 8156 record the open question. Searches of Open Math Agents, Left to Solve and the personal notebook located the earlier fixed-count theorem. A finite check used five polynomials at three offset-stride pairs. It checked 54,513 individual factors against direct recurrence values and modular fast doubling, 534 rank bounds and 360 finite-sample distribution inequalities. [Canonical issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind) · [Earlier theorem](https://github.com/vincentkoc/solved-conjectures/pull/648)

Lean 4.33.1 independently rebuilt and kernel-replayed the external proof and 24 notebook modules. All 70 named axiom reports, including the two imported Erdős–Kac declarations and the 13 declarations audited in the new notebook proofs, used only `propext`, `Classical.choice` and `Quot.sound`. All 282 transitive Formal Conjectures sources matched the pin.

Codex assisted with the formalization.
