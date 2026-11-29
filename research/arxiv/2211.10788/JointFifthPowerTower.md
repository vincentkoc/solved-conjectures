# The three earlier Hosoya tests and the full fifth-power tower

The quadratic, cubic and quartic tests together with every positive fifth-power test exclude a set of primes of relative natural density **287/744**. Every prime in this set divides no term on either Hosoya diagonal. Among all primes, the subset that passes the first three tests and first fails at degree $5^{e+1}$ has density $(11/450)125^{-e}$, for every $e\ge0$. Thus the higher powers add exactly $11/55{,}800$ to the earlier four-test density $347/900$. [Ordinary densities and lower bound](HosoyaFifthTowerJointOrdinary.lean.in) · [Earlier four-test result](QuinticJointDensity.md) · [Single fifth-power tower](ExactFifthPowerTower.md)

For instance, at the prime 214451 the source and target root counts at degrees 3, 4 and 5 are respectively $(1,1)$, $(0,2)$ and $(5,5)$. The quadratic test also passes since $-1$ is a nonsquare. At degree 25 the counts become $(25,0)$. These counts were checked by evaluating the Dickson polynomials on every residue. The prime 183301 in the single-tower proof also first fails at 25, but the earlier quadratic test already excludes it. [Polynomial tests](HosoyaQuarticPrimeTests.lean)

## Conditional law at every depth

Let $W$ be any real function of the seven earlier fixed-root counts. In a common finite normal field, the average of $W$ times the first-failure indicator at degree $5^{e+1}$ equals $2/(25\cdot125^e)$ times the average of $W$ restricted to automorphisms fixing $\sqrt5$. Both averages use the full Galois group as denominator. This identifies the interaction with every statistic of the earlier tests. [Conditional law](HosoyaFifthTowerOldStatistics.lean) · [Joint splitting field](HosoyaFifthTowerJointFields.lean)

The group argument applies more broadly to any weight invariant under left multiplication by $d$th powers, for $d$ coprime to five. On a finite quotient of order coprime to $d$, each quotient element has a $d$th root. Lifting this root and taking its $d$th power provides a representative that preserves the weight. Thus the weight is uniform over the quotient. For the seven earlier polynomials one may take $d=24$, since each has at most four roots. [Weighted quotients](HosoyaTowerWeightedQuotients.lean)

At $n=5^{e+1}$ the stabilizer of a primitive $n$th root is normal and has relative index $5^e$ in the stabilizer at level five. Inside the higher stabilizer the two radical shifts range over $(\mathbb Z/n\mathbb Z)^2$, with four pairs giving a first failure. Both the relative cyclotomic quotient and the translation group have order a power of five. The preceding weight argument therefore applies twice. Passing from the fifth-root stabilizer to the event fixing $\sqrt5$ uses the inversion witness from the four-test calculation. [Cyclotomic index and weights](HosoyaTowerRelativeCyclotomy.lean) · [Higher translation law](HosoyaFifthTowerWeightedLaw.lean) · [Earlier inversion calculation](HosoyaQuinticJointCyclotomy.lean)

## From group counts to primes

The earlier tests have exclusion density $13/36$. Their surviving mass on automorphisms fixing $\sqrt5$ is $11/36$ in the full group. The finite root-count theorem transfers the conditional law to ordinary relative prime counts. Through the first $r$ fifth-power levels the union has density
$$
\frac{13}{36}+\frac{55}{2232}(1-125^{-r}).
$$
For every counting cutoff, the extra primes beyond this truncation form a subset of the tail of the single fifth-power tower. Its limiting mass tends to zero. Letting $r$ increase gives $287/744$. [First-failure counts](HosoyaFifthTowerJointFirstCounts.lean) · [Finite truncations](HosoyaFifthTowerJointTruncations.lean) · [Infinite union](HosoyaFifthTowerJointDensity.lean)

## Scope and replay

DeepMind asks whether infinitely many distinct primes occur as **values** of $2F_n+F_{n+2}$ for $n\ge0$. The prime-value question remains open. The density here is exact for the stated exclusion tests. It gives a lower bound for primes absent as divisors from both diagonals. Moree and Stevenhagen treat the underlying Lagarias recurrence and obtain the full divisor density under GRH. The joint density for this selected tower is unconditional. Live DeepMind, Open Math Agents and Left to Solve searches found the canonical question, its statement PR and the earlier notebook partial results. [Pinned declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Ching et al., Question 1](https://arxiv.org/abs/2211.10788) · [Moree and Stevenhagen](https://arxiv.org/pdf/math/9912253) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents/issues?q=Hosoya) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind)

Use the pinned environment and the two external packages documented in the earlier tower proof. Run its snapshot and path setup, including the ordinary adapter copies. From the notebook root, copy the two fifth-power adapters into the same snapshot and select the joint target. [Environment and source pins](PrimaryTowerDensity.md#scope-and-replay)

```sh
for module in HosoyaFifthTowerOrdinary HosoyaFifthTowerJointOrdinary; do
  file="$snapshot/research/arxiv/2211.10788/$module.lean"
  cp "$file.in" "$file"
done
(cd "$FC" && lake env sh -ec '
  export LEAN_PATH="$1/.lake/build/lib/lean:$LEAN_PATH:$3"
  export LEAN_SRC_PATH="$1/vendor:$1:$LEAN_SRC_PATH:$4"
  python3 "$2/scripts/replay-research" HosoyaFifthTowerJointOrdinary
' sh "$PORT_LEAN" "$snapshot" "$pnt_path" "$pnt_src")
```

Lean 4.33.1 rebuilt and independently kernel-checked all 137 notebook modules in the ordinary theorem’s dependency closure. The 283 transitive Formal Conjectures sources matched the pinned commit byte for byte. The two external packages supplied 197 previously audited Tau Ceti sources and 15 PrimeNumberTheoremAnd and Architect modules. The 16 named axiom reports in the nine new proof files used only `propext`, `Classical.choice` and `Quot.sound`.

Codex assisted with this formalization.
