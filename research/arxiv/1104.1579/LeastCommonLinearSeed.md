# The least common linear seed for infinite polynomial Cunningham chains

Under Jones's recurrences $T_0=aX+b$ and $T_{n+1}=XT_n+\varepsilon$, every iterate starting at $3(X-1)$ is irreducible over $\mathbb Q$ for either sign. Among all integral linear seeds with positive leading coefficient whose two chains are both infinite, the least leading coefficient is $3$, and its only possible constant term is $-3$. [All-index irreducibility and minimum](CunninghamLeastSharedLinearSeed.lean) · [Jones, Definition 1.2 and Corollary 1.6](https://arxiv.org/pdf/1104.1579)

The lower bound uses two earlier results. An integral common linear seed must satisfy $a\ge2$ and $b=-a$. At $a=2$ the minus term of index three factors as $(X^2-X-1)(2X^2+1)$. Jones established infinite polynomial chains of each kind. An earlier notebook theorem supplied common seeds for both signs, for example $2048(X-1)$. The minimum concerns a single seed chosen before either sign. [Necessary shape](CunninghamInfiniteSharedLinearChains.lean) · [Factorization at two](SmallestBalancedChains.md) · [Larger common seeds](InfiniteCommonLinearSeeds.md)

## Why a finite search covers every index

For $n\ge3$ put $N=n+2$ and $\ell=-3\varepsilon$. Multiplication of the iterate by $-\varepsilon(X-1)$ gives the sparse polynomial $F=1+\ell X^N-2\ell X^{N-1}+(\ell-1)X^{N-2}$. Reversal of a polynomial with degree bound $N$ means $R(G)=X^NG(1/X)$. If $T_n$ factors, reversing one factor supplies an integral $G$ with $GR(G)=FR(F)$. The existing reciprocal-root exclusion reduces irreducibility to showing that each such $G$ is $F$ or $R(F)$ up to sign. The outer coefficients of $G$ multiply to $\ell$. Since $|\ell|=3$ is prime, reversal and a sign choice give constant coefficient 1 and leading coefficient $\ell$. [Reduction from factorization](CunninghamEventualBalancedIrreducibility.lean) · [Endpoint normalization](CunninghamEndpointSearchSound.lean)

Compare coefficients from both ends. Each choice of the next low coefficient determines the next high coefficient, and their squares reduce the remaining coefficient energy. A match of the three high coefficients spends the entire remaining energy together with the prescribed constant term. When the ends meet, $G(1)=0$ fixes a possible middle coefficient. The squared coefficient sum and the correlations at lags one and two test every completion. The verifier takes an integer $\ell$ and a search depth. Its soundness theorem quantifies over every $N\ge5$. [Coefficient search](CunninghamBalancedEndpointVerifier.lean) · [Correlations](CunninghamSparseEndpointCorrelation.lean) · [Energy and equality](CunninghamSparseEndpointRigidity.lean)

At $\ell=3$ the kernel certificate uses depth 34, and at $\ell=-3$ it uses depth 85. In an independent integer enumeration the two trees contained 3,943 and 48,616 states. Neither admitted an alternative completion. The seed itself is linear. At indices one and two the degrees are two and three, and the earlier rational-root classification excludes reducibility. This uses the reflected-product search of Sawin, Shusterman and Stoll, as in the earlier coefficient-two calculation. [Finite certificates](CunninghamSeedThreeCertificates.lean) · [Rational roots](CunninghamPrimePowerRationalRoots.lean) · [Sawin, Shusterman and Stoll, §4](https://arxiv.org/pdf/1803.10811)

At $X=2$ the common seed evaluates to the prime 3. Both canonical integer chains then have exact length two: their first three terms are $3,7,15$ and $3,5,9$. Evaluation recovers the integer recurrences at every index. Jones's integer conjectures of infinitely many seeds at each positive exact length remain open. [Evaluation theorem](CunninghamPolynomialLengths.lean) · [Exact lengths at 3](CunninghamSameSeedLengths.lean) · [Pinned DeepMind predicates](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean)

## Checks and replay

For both signs and each index from 0 through 30, an independent finite-field calculation found a prime preserving the degree at which the iterate was irreducible. The largest witnessing prime in this search was 1,153.

Lean 4.33.1 rebuilt and independently kernel-replayed 31 notebook modules including the declaration audit. All 107 axiom reports covering 41 named declarations used at most `propext`, `Classical.choice` and `Quot.sound`; 9 reports were axiom-free. Both finite-search certificates use `propext` only. The 282 recursively compiler-resolved Formal Conjectures source files, including umbrella imports, matched `f606af160664c5a10952e9a957b100a1cd45bbeb`. The mathlib pin was `0df444a360eaa60ab8c11dca51a86af692955474`.

The pinned Cunningham file matched the live DeepMind blob. The three matching DeepMind items were the formalization issue and two statement PRs. The eleven linked Open Math Agents reductions and the three Cunningham records among 26,274 Left to Solve entries concern integer prime seeds. The notebook's earlier common-seed construction, coefficient-two factorization and eventual-irreducibility theorem leave the all-index minimum at coefficient three to the certificates here. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Canonical source PR](https://github.com/google-deepmind/formal-conjectures/pull/4770) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents/pull/25441) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind) · [Common-seed construction](https://github.com/vincentkoc/solved-conjectures/pull/356) · [Coefficient two](https://github.com/vincentkoc/solved-conjectures/pull/372) · [Eventual cutoff](https://github.com/vincentkoc/solved-conjectures/pull/387)

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" CunninghamLeastSharedLinearSeed)
~~~

Codex assisted with the formalization.
