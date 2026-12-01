# Residue profiles of two sets with prime sums

Suppose \(A,B\subseteq\{1,\ldots,N\}\) have size at least \(N^{0.49}\) and their sumset contains no composite. For each prime \(p\), draw from \(A\) or \(-B\) with equal probability, uniformly within the selected set, and reduce the draw modulo \(p\). Write \(h_p\) for the resulting distribution and \(U_p\) for the uniform distribution on the \(p\) residues. Give \(p\le Q\) weight \(\log(p)/p\).

For every \(\varepsilon>0\), all sufficiently large \(N\), and **every** cutoff \(N^{0.49}\le Q\le\min(|A|,|B|)\), the weighted means obey
\[
 \operatorname{mean}_{p\le Q}\chi^2(h_p,U_p)\le \frac1{49}+\varepsilon,\qquad
 \operatorname{mean}_{p\le Q}\operatorname{TV}(h_p,U_p)\le\frac1{14}+\varepsilon .
\]
In particular one may take \(Q=\min(|A|,|B|)\). Small elements and prime sums equal to \(p\) stay in both distributions. These are necessary conditions on a counterexample. Green's assertion that a composite sum must occur remains open. [Pinned Green 58](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/58.lean) · [Existing real-to-integer exponent reduction](https://github.com/lefttosolve2/open-math-agents/pull/113723)

## The finite inequality

Put \(a=|A|,\ b=|B|,\ W=\sum_{p\le Q}\log(p)/p,\ \theta=\sum_{p\le Q}\log p\). Define \(D=\sum_{p\le Q}(\log(p)/p)\chi^2(h_p,U_p)\) with \(\chi^2(h_p,U_p)=p\sum_r(h_p(r)-1/p)^2\). If \(a,b>0\), the finite bound is
\[
 4(D+W)\le 2\log(N+1)+\theta\left(\frac1a+\frac1b+\frac{2\min(a,b)}{ab}\right).
\]
Indeed an opposite-side collision modulo \(p\) implies \(p\mid x+y\). The primality of \(x+y\) then forces \(x+y=p\). These exceptional pairs form a matching with at most \(\min(a,b)\) edges. For same-side collisions each pair of distinct elements contributes at most the logarithm of its distance across all its prime divisors. A repeated element contributes \(\theta\). Expanding the square of the full reflected histogram gives the displayed inequality. This uses Gallagher's larger-sieve argument. Green and Harper developed uniform-fibre estimates for the inverse sieve problem. [Gallagher, “A larger sieve”](https://doi.org/10.4064/aa-18-1-77-81) · [Green and Harper, §3](https://arxiv.org/abs/1311.6176)

For \(Q\ge1\) we use \(W\ge\log Q-5\). Legendre's bound for the prime valuations of \(Q!\), followed by Stirling's lower bound, gives \(\log Q-1\le\sum_{p\le Q}\log(p)/(p-1)\). The difference from \(W\) is at most \(4\) by summing
\[
 \frac{\log p}{p(p-1)}\le4\left(\frac1{\sqrt{p-1}}-\frac1{\sqrt p}\right).
\]
If \(N^\beta\le Q\le\min(a,b)\), \(\beta>0\), Chebyshev's bound on \(\theta\) yields the explicit estimate
\[
 2\beta D\le(1-2\beta)W+5+\beta(\log 2+2\log 4).
\]
At \(\beta=1/2\) the entire unnormalized divergence is at most \(5+\tfrac12\log 2+\log 4\). At \(0.49\), dividing by \(W\) gives the first asymptotic bound, uniformly over the cutoffs. Cauchy–Schwarz within each residue space and again across the primes gives \(4(\sum_{p\le Q}(\log(p)/p)\operatorname{TV}(h_p,U_p))^2\le WD\).

## Replay

`Green58WeightedProfileBudget.bound` gives the finite collision inequality. `Green58FiniteProfileStability.scaled` gives the explicit \(\beta\)-dependent estimate. `Green58CriticalPairBounds.profile_049` and `square_root_budget` use the pinned sumset and composite predicate.

From the notebook root set `runner="$PWD/scripts/replay-research"`, then run `(cd "$FC" && lake env python3 "$runner" Green58CriticalPairBounds)` with the documented pinned Formal Conjectures checkout. The independent run compiled and replayed ten new modules and both notebook inputs at Lean 4.33.1. All 43 new named declarations and six public input declarations used axioms among `propext`, `Classical.choice` and `Quot.sound`. The generated comparison checked the original theorem type and a specialization at the smaller of the two set sizes. The pinned host inventory covered 282 sources and 1,410 object components. Direct enumeration of all 97 ordered nonempty prime-sum pairs in \([1,8]\) checked the finite inequality at 1,455 pair/cutoff choices, including cases where a prime equals the sum. Replay SHA-256 `476bd5cf44f3cfbb077ec9513442a4de95db6a0fc25ecfd0567122e90d05482f`.
