# Green 33 · independent shifts with a fixed kernel

Fix a quotient of a cyclic group of order $N$ whose kernel has order $K$. Independently translate every quotient layer of $T$ by a uniform kernel element. If $N\to\infty$, $|T|/\sqrt N\to\sqrt2$ and $|T+T|/N\to1$, the fraction of the group covered after translation converges in probability to
$$
1-(1-1/K)^K.
$$
For $K=2$ this is $3/4$, and for $K=3$ it is $19/27$. In particular, for every fixed $K\ge2$, the probability of full coverage tends to zero. The result applies to near-full original sumsets and to either quotient parity. [Mean](Green33FixedKernelMean.lean) · [Concentration](Green33FixedKernelConcentration.lean)

Take a uniform physical target independently of the layer shifts, and let $R$ count its **unordered** representations after translation. Each diagonal pair counts once. The generating function $\mathbb E[z^R]$ converges uniformly for $0\le z\le1$ to $(1+(z-1)/K)^K$, the generating function of $\operatorname{Binomial}(K,1/K)$. This theorem averages over both the target and the shifts. The convergence in probability above concerns the covered fraction for an individual shift. [Representation count](Green33KernelRepresentations.lean) · [Uniform generating-function theorem](Green33BinomialSlideLaw.lean)

The pinned Green 33 proposition is equivalent to the following assertion. **For every positive $K$** there is a sequence of strict cyclic bases at growing orders $N=mK$, with size coefficient tending to $\sqrt2$, on which both laws hold for the projection to $\mathbb Z/m$. The forward direction uses the earlier reduction to multiples of a prescribed divisor. The reverse takes $K=1$ and forgets the shifts. Existence of an unrestricted critical family remains open. [Witness equivalence](Green33FixedKernelWitnesses.lean) · [Divisibility reduction](Green33DivisibleOrder.lean) · [Pinned DeepMind statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean)

## Finite error

Let $\pi:H\twoheadrightarrow\mathbb Z/m$ be a quotient of any finite abelian group of order $N$ with kernel order $K$. Choose any subset $B\subseteq T$ on which $\pi$ is injective. Write
$$
 C=\binom{|T|+1}{2}-|T+T|,\qquad H_0=N-|T+T|,\qquad L=\binom{|T|+1}{2}-\binom{|B|}{2}.
$$
Here $C$ counts excess unordered pairs, $H_0$ counts missing targets, and $L$ counts all pairs outside the distinct pairs from $B$. At every $z\in[0,1]$,
$$
 \left|\mathbb E[z^R]-(1+(z-1)/K)^K\right|\le(C+H_0+2L)/N .
$$
At $z=0$ this also bounds the error in mean coverage. The bound can exceed one on small or dense examples. [Finite generating-function estimate](Green33BinomialSlideLaw.lean) · [Finite coverage estimate](Green33KernelCoverageError.lean)

Keep in $B$ the points having no companion in their quotient fibre. If $D$ is the largest multiplicity of a nonzero difference, then $|T\setminus B|\le(K-1)D$. Every discarded point gives an ordered pair at one of the $K-1$ nonzero kernel differences. The notebook's translation-overlap bound gives $D=o(\sqrt N)$ under the near-full hypotheses, so $L=o(N)$ at fixed $K$. [Finite removal bound](Green33KernelSingletons.lean) · [Asymptotic removal](Green33FixedKernelTrimming.lean) · [Translation-overlap estimate](TRANSLATE-OVERLAP.md)

In row $c$, write $q_c$ for the number of distinct occupied label pairs $\{i,c-i\}$ of $B$. These pairs use disjoint shifts. Each pair hits a fixed target with probability $1/K$, giving the exact generating function $(1+(z-1)/K)^{q_c}$. Initially each pair covers at most one target in its row. Counting slots gives $\sum_c q_c=\binom{|B|}{2}$ and $\sum_c |q_c-K|\le C+H_0+L$. Restoring the omitted representations costs at most $L/N$ in the generating function. For concentration, every layer has at most $K$ points, so the finite variance estimate is at most $K|T|^3/(4N^2)$. [Matching calculation](Green33MixedSlideDistribution.lean) · [Row counts](Green33KernelRowBudgets.lean) · [Hit polynomial](Green33KernelHitPolynomial.lean) · [Coverage comparison](Green33KernelSlideMean.lean) · [Independent-coordinate variance](SLIDE-SURVIVAL-FLOOR.md)

## Checks

Independent exhaustive enumeration verified 15,103 individual binomial coefficients for 8,528 fixed targets across 826 injectively projected subsets. A separate enumeration evaluated the finite generating-function bound at five arguments on 6,038 subsets and 134,118 shifts modulo common translation. On this small grid every error budget was at least one. For a nontrivial budget, deleting the two points in the repeated fibre of Lewis's 18-element order-130 basis leaves 16 points and 29 holes. Direct row enumeration at $K=2$ gives mean coverage $11007/16640$, absolute error $1473/16640$ and bound $48/65$. [Lewis seed and attribution](QUARTIC-SEED.md)

Replay `Green33FixedKernelWitnesses` with the notebook runner. The fresh build and independent kernel replay checked all 43 notebook modules in the witness closure. All 50 public declarations in the 12 new modules and the literal comparison used only standard Lean axioms. The type comparison uses the literal proposition at DeepMind revision `f606af160664c5a10952e9a957b100a1cd45bbeb`. Codex assisted with the Lean proofs. [Replay instructions](../README.md#replay) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1589) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/3613) · [Left to Solve](https://lefttosolve.com/api/problems/Green33.green_33) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents/issues?q=%22Green33%22+%22binomial%22)
