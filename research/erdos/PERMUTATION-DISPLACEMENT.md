# Mean squared displacement and consecutive sums

For a permutation \(p\) of \(1,\ldots,n\), write \(A(p)\) for the number of distinct sums of nonempty consecutive intervals. Put \(E(p)=\sum_i(p(i)-i)^2\). For every fixed \(C\ge0\), permutations with \(E(p)\le Cn\) satisfy both
\[
 A(p)=o(n^2),\qquad A(p)\ge n^{2-1/k}\quad\text{eventually for every integer }k\ge1.
\]
Both estimates are uniform in the permutation. Conversely, any sequence with \(A(p_n)\ge\delta n^2\) eventually for fixed \(\delta>0\) has \(E(p_n)/n\to\infty\). The condition permits arbitrarily many disjoint adjacent transpositions. [Upper estimate and divergence](Erdos34DensityDisplacement.lean) · [Lower estimate](Erdos34NearQuadraticDisplacements.lean)

Let \(B=A(\mathrm{id})\). At every \(n\ge1\) the finite estimates are
\[
 A(p)\le B+2\sqrt{BnE(p)},\qquad B\le A(p)+2\sqrt{A(p)nE(p)}.
\]
Write the sums as differences of prefix sums. Relative to any reference permutation \(q\), if all but \(e\) of the \(n+1\) prefix discrepancies lie in \(D\subset\mathbb Z\), then \(A(p)\le |D-D|A(q)+en\). For \(q=\mathrm{id}\) all discrepancies are nonnegative and twice their sum equals \(E(p)\). Truncating at an integer threshold and optimizing gives the finite comparison. [Transfer for arbitrary references](Erdos34ConsecutiveSumTransfer.lean) · [Energy identity](Erdos34PrefixExcessEnergy.lean) · [Two-sided estimate](Erdos34PermutationStability.lean)

The identity permutation reduces to the classical multiplication table by factoring twice an interval sum. The upper proof gives the qualitative zero-density multiplication-table theorem using periodic prime weights, the Chinese remainder theorem and divergence of the sum of reciprocals of primes. The lower proof bounds the largest divisor fibre using the notebook's existing divisor estimate. Konieczny attributes the identity-permutation asymptotics to Erdős–Harzheim and Ford, and treats a bounded number of arithmetic pieces with bounded slopes in Example 6.2. The present hypotheses concern the total squared displacement. Hegyvári settled the original negative question. [Konieczny, §§1 and 6](https://arxiv.org/pdf/1504.07156) · [Ford](https://doi.org/10.4007/annals.2008.168.367) · [Divisor estimate](../arxiv/1104.1579/CunninghamJonesUniformDivisors.lean) · [Pinned question and historical references](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/34.lean) · [Existing Lean solution](https://github.com/plby/lean-proofs/blob/main/src/v4.29.1/ErdosProblems/Erdos34.lean)

## Verification

At the pinned Lean 4.33.1 checkout, run the notebook replay runner with the bare modules `Erdos34NearQuadraticDisplacements` and `Erdos34PermutationStability`. Independent replay rebuilt and checked the fourteen new modules and the signed divisor input. The generated host comparison audited 75 declarations, including four from the divisor input, against the original inclusive-interval definition. Their axiom reports used subsets of the three standard axioms. Finite checks covered 46,233 permutations through order eight, 470,908 threshold choices and 89,438 arbitrary reference or exceptional-cut configurations. Receipt SHA-256 `a79499aec410f097b829a106994f378e631df7722591ed9e9fa656b0df73fcd0`.
