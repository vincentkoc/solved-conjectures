# Direct rounding for generalized Sidon sets

Write $R(g,N)$ for the maximum size of a subset of $\{0,\ldots,N-1\}$ with at most $g$ ordered pairs per sum, including the diagonal. If $g,N\to\infty$, $g/N\to0$ and $\log(N)/g\to0$, then
$$
\frac{R(g,N)}{\sqrt{gN}}\ \longrightarrow\ \sigma .
$$
Here $\sigma$ is the Cilleruelo–Ruzsa–Vinuesa supremum of the mass of a nonnegative density on $[0,1]$ with pointwise autoconvolution at most one. The notebook identifies $\sigma=1/\sqrt{c_\infty}$ for the pinned Green 35 constant. Under the literal Erdős 158 predicate, which counts pairs $a\le b$, the maximum is exactly $R(2g,N)$ and the coefficient relative to $\sqrt{gN}$ is $\sqrt2\,\sigma$. The direct proof covers caps growing faster than $\log N$. The previous transfer covers all growing sublinear caps under the published iterated lower-limit hypothesis. The infinite-set conjecture at fixed cap remains open. [Direct limits](Green35SidonDirectLimit.lean) · [Pointwise constant and previous transfer](GREEN-35-SIDON-JOINT-LIMIT.md) · [Diagonal identity](Green35SidonUnordered.lean) · [Pinned Green 35](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/35.lean) · [Pinned Erdős 158](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/158.lean)

## Finite bound

For positive integers $G,N$ with $3G\le N+1$ and $16\log(2N+2)\le G$, put $\delta=\sqrt{4\log(2N+2)/G}$. Then
$$
\sigma(1-2\delta)(1-\delta)
\sqrt{\frac{N+1-2G}{N}\frac{2G}{2G+1}}
\ \le\ \frac{R(G,N)}{\sqrt{GN}}\ \le\ \sigma .
$$
The lower bound holds for each admissible length and cap. Taking limits in its three loss factors gives the result above. [Explicit lower factor](Green35SidonRoundingRate.lean) · [Finite upper bound](Green35SidonGreenBound.lean)

Smooth an $n$-site unit-mass profile by averaging over $h$ consecutive sites. If its window bound is $M$, the resulting coefficients $q_i$ satisfy $nhq_i^2\le2M$. Its polynomial square has each coefficient at most $(h+1)M/(nh)$. The first estimate makes the scaled coefficients valid inclusion probabilities. The second controls simultaneous sum counts. Choosing $h=2G$ leaves $n=N+1-2G$ input sites. [Site bound](Green35SidonRoundingProfile.lean) · [Polynomial smoothing](Green35PolynomialSmoothing.lean) · [Finite existence theorem](Green35SidonRoundingCertificate.lean)

Choose sites independently with those probabilities and write $T$ for the expected size. For each sum the strict unordered pairs have disjoint endpoint sets. Their exponential moments therefore factor exactly. The single possible diagonal accounts for the difference between twice the strict count and the ordered count. Combining the size and fibre estimates gives failure budget $\exp(-\delta^2T)+2N\exp(-\delta^2G/4)$. When this is below one, some set has size greater than $(1-2\delta)T$ and satisfies every ordered cap. [Matching product](Green35SidonSamplingLaw.lean) · [Fibre counts](Green35SidonSamplingPairs.lean) · [Rounding theorem](Green35SidonRoundingFinite.lean)

Martin and O’Bryant use independent sampling to obtain the coefficient $2/\sqrt\pi$ in this range. Cilleruelo, Ruzsa and Vinuesa use smoothing and Bernoulli rounding for the optimal variational constant, crediting earlier work of Cilleruelo and Vinuesa. The finite factor above combines these methods with the notebook’s window approximation. [Martin–O’Bryant, Proposition 3.8 and Theorem 3.9](https://arxiv.org/pdf/math/0410004) · [Cilleruelo–Ruzsa–Vinuesa, Remark 5.2 and §§5–6](https://arxiv.org/pdf/0909.5024)

## Verification

Run the focused replay from the notebook with a compatible Lean 4.33.1 checkout in `FC`.

```sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" Green35SidonDirectLimit)
```

Independent finite enumerations checked 22,760 matching sums and 210,156 smoothed coefficient inequalities. The nine rounding modules print 37 axiom reports. The live DeepMind Sidon-rounding search returned the greedy construction for Erdős 44. The related Left to Solve entries for Erdős 158 concern infinite sets. Codex assisted with the formalization. [Greedy construction](https://github.com/google-deepmind/formal-conjectures/pull/5787) · [Infinite Sidon result](https://github.com/lefttosolve2/open-math-agents/pull/27798) · [Infinite-problem reduction](https://github.com/lefttosolve2/open-math-agents/pull/20895)
