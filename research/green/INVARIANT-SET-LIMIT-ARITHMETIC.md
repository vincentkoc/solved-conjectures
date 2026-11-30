# Arithmetic of invariant-set probabilities

Let $i(n,k)$ be the proportion of permutations of $[n]$ preserving some $k$-element set, and write $p(k)$ for its limit as $n$ grows. Then $(p(k))_{k\ge0}$ is linearly independent over $\mathbb Q$. In particular all the limits are distinct, $p(0)=1$, and each $p(k)$ with $k>0$ is transcendental. The pinned Green 87 strict monotonicity statement is equivalent to weak decrease of the explicit sequence below. The direction of the comparisons remains open. [DeepMind statement and finite definitions](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/87.lean)

## Finite and limiting laws

The module `Green87InvariantSubpartitions.fixes_iff` identifies the literal invariant-subset event with a submultiset of the full cycle partition having sum $k$. Fixed points supply singleton parts. A partition with multiplicities $m_j$ has probability $1/\prod_j j^{m_j}m_j!$. Removing all parts of a chosen length $j$ gives a finite convolution with coefficients $1/(j^c c!)$ at index $jc$. Inverting the formal factor $\exp(X^j/j)$ shows that forbidding this length multiplies the limit of an event depending on the other lengths by $\exp(-1/j)$. This yields joint independent Poisson limits for arbitrary finite capped counts. Britnell and Wildon give the capped table for the infinite permutation proportion in their Lemma 3. Their Proposition 2 characterizes universal short partitions. The notebook supplies its own finite-to-limit proof using the pinned permutation cardinality. [Britnell–Wildon, §2](https://arxiv.org/abs/1511.04106)

## The highest exponential term

Fix $k>0$ and a positive common multiple $L$ of $1,\ldots,k$. Condition on the multiplicities of parts $i\le\lfloor k/2\rfloor$, capped at $k$. For a low profile that fails to make $k$, a high part $j>k/2$ must be absent exactly when the low profile can make $k-j$. Two high parts already exceed $k$. Summing the resulting disjoint profile probabilities expresses $1-p(k)$ as a rational polynomial in $x=\exp(-1/L)$ of degree exactly
\[
D(L,k)=\sum_{j=1}^{k} L/j.
\]

A profile allowing any high part has degree strictly smaller than $D(L,k)$. If every high part is forbidden, all remainders from $0$ through $k-\lfloor k/2\rfloor-1$ are attainable. For each low $i$, a representation of $k\bmod i$ uses zero copies of $i$. Adding $\lfloor k/i\rfloor$ copies would make $k$. Consequently no low count is saturated, and this profile contributes a positive monomial at the top degree. The profile of $k-1$ ones provides such a contribution, including the empty profile at $k=1$. See `Green87HarmonicLeadingCoefficient.leading` and `Green87PositiveHarmonicWitness.leading_positive`.

On each finite prefix one can take the same $L$. The degrees increase strictly with $k$, including degree zero for $p(0)$. Evaluation at the transcendental $x$ therefore preserves rational linear independence. The exponential transcendence step uses the pinned mathlib exponential approximation in Yuyang Zhao's Lindemann–Weierstrass development. Exact row formulas and finite numerical monotonicity computations are prior work. The asymptotic order and recent asymptotic profile concern growth with $k$. [Britnell–Wildon](https://arxiv.org/abs/1511.04106), [Eberhard–Ford–Green](https://arxiv.org/abs/1507.04465), [Green–Sawhney](https://arxiv.org/abs/2604.28116), [Veljjanoski's finite computations](https://github.com/veljjanoski/green87-fixing-k-set)

## Scope and verification

The main declarations are `Green87InvariantProbabilityIndependence.independent`, `Green87InvariantLimitArithmetic.converges`, `Green87InvariantLimitArithmetic.transcendental` and `Green87InvariantLimitArithmetic.canonical_reduction`. The first takes exactly the quantified limit hypothesis of DeepMind's open declaration. The last proves equivalence with `Antitone limitValue`. Independent work already formalized existence of the limits on Open Math Agents. The notebook makes no priority claim for the finite Poisson table. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1743), [DeepMind source PR](https://github.com/google-deepmind/formal-conjectures/pull/7809), [OMA convergence proof](https://github.com/lefttosolve2/open-math-agents/pull/1348)

Lean 4.33.1 independently rebuilt and kernel-replayed all 31 modules. The 149 named reports on the development objects, clean replay objects and exact pinned comparison agree and use only standard axioms. The upstream inventory covers 282 sources and 1,410 object components. Direct enumeration checked all 46,234 permutations in dimensions $0$ through $8$. A second exact rational enumeration checked the predicted positive highest coefficient for $1\le k\le14$. The replay log SHA-256 is `e1c489ab7d6157713978f6e2bc31c5697fe011aec2bbd86a8b03f1ae71240dd7`.

From the pinned Formal Conjectures Lake environment run the notebook replay script on `Green87InvariantLimitArithmetic`.
