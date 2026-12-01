# A marginal stability bound for heptagon codes

Let $A$ be a nonempty admissible set for Green 38 in $(\mathbb Z/7)^n$. Thus each pair of distinct words differs in some coordinate by a residue outside $\{-1,0,1\}$. Write $P_i$ for the distribution of coordinate $i$ under a uniform random word of $A$, $u$ for the uniform law on seven letters, and $\vartheta=7\cos(\pi/7)/(1+\cos(\pi/7))$ for Lovász's upper bound. There is an absolute $\delta>0$ such that at every block length,

$$\log |A|+\delta\sum_{i=1}^n \left(\sum_{a=0}^6 |P_i(a)-1/7|\right)^2
   \le n\log\vartheta.$$

For each $\varepsilon>0$, some $0<r_\varepsilon<\vartheta$ satisfies $|A|\le r_\varepsilon^n$ for every such code with total squared marginal deviation at least $\varepsilon n$. Consequently, any sequence whose exponential growth tends to the Lovász bound must have mean squared marginal deviation tending to zero. The coordinates can have different distributions, and the words may have different empirical compositions. The unrestricted exponential improvement asked for in **Green38.green_38.upper** remains open. The penalty is quantified by existence of a universal positive constant. [Pinned Green 38](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/38.lean), [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1594).

The formal endpoints are **Green38VertexFrequencyPenalty.finite_penalty** and **Green38VertexFrequencyPenalty.biased_rate**. The deviation uses the full $\ell^1$ distance, which is twice the total variation distance.

## The seven-letter matrix certificate

Write $\gamma=1/\vartheta$. For every letter $a$ and real $t$, one constant $C\ge0$ permits a Hermitian positive semidefinite matrix $M$ with the following properties. Its diagonal is $1+Ct^2$, it vanishes off the diagonal and cycle edges, and $M-vv^*\succeq0$, where

$$v(x)=\sqrt\gamma\,[1+t(7\,\mathbf 1_{x=a}-1)].$$

First take $a=0$. The ordinary Lovász kernel $K$ has diagonal one and edge weights $(2\cos(\pi/7))^{-1}$. After subtracting the constant rank-one matrix with entries $\gamma$, the kernel in the character basis has exactly three zero frequencies, $0,3,-3$. The other four eigenvalues are strictly positive. A perturbation of a cycle edge by the wave of frequency $h$ sends frequency $k$ to $k+h$. With $h=3,-3$, this leaves zero compression to the pair $3,-3$. Its action on the constant wave still has a nonzero coefficient at $h$ because $1+e^{-2\pi i h/7}\ne0$.

Set $f(x)=7\mathbf 1_{x=0}-1$. Choose the two conjugate edge coefficients so that the linear edge perturbation $E$ on the constant vector has the same $3,-3$ components as $7\gamma f$. Then $H=E-\gamma(f\mathbf 1^*+\mathbf 1 f^*)$ has zero compression to all three zero frequencies. This step recovers the two high harmonics omitted by the ordinary constant handle. It gives a first-order weight change at any individual letter by cyclic translation.

For a nonnegative diagonal matrix $D$ and Hermitian $H$ vanishing on its kernel block, solve $H=DR+RD$ by taking $R_{ij}=H_{ij}/(D_{ii}+D_{jj})$ off the zero-denominator block and zero there. The product $(I+tR)^*D(I+tR)$ is positive semidefinite. A scalar diagonal dominates $R^*DR$ together with the quadratic term from $vv^*$, yielding the stated certificate for every $t$. See **Green38MarginalThetaPerturbation.regularize**, **Green38HeptagonKernelTangent.compressed**, and **Green38RegularizedVertexTilt.translated_certificate**.

## Tensorization and the cost of a biased letter

Take the entrywise product of the coordinate certificates restricted to the code. The Schur product theorem preserves positive semidefiniteness. On distinct codewords the product vanishes, because some coordinate is a nonedge. Testing the resulting diagonal minus a rank-one matrix against its weight vector gives

$$\sum_{x\in A} \prod_i v_i(x_i)^2 \le \prod_i(1+Ct_i^2).$$

In coordinate $i$ select a most frequent letter $a_i$ and put $s_i=7P_i(a_i)-1$. Choose $t_i=s_i/(C+144)$, so $0\le t_i\le1/2$. Taking logarithms through the arithmetic–geometric mean inequality gives a gain of at least $s_i^2/(C+144)$ in coordinate $i$. Here $\log(1+y)\ge y-2y^2$ for $y\ge-1/2$, and $7\mathbf 1_{x=a_i}-1$ takes the values $-1,6$. Since $\|P_i-u\|_1\le2s_i$, the proof yields $\delta=1/(4(C+144))$ for the certificate's $C$. See **Green38ShiftedHandleNorm.weighted_code** and **Green38ProductMarginalEntropy.log_budget**.

## Relation to prior work

Lovász proved the unrestricted theta upper bound. The published OMA proofs specialize its Fourier argument to the pinned predicate. Marton introduced the composition-sensitive theta bound for probabilistic graphs. The result here supplies a quadratic loss in the seven-letter deviations, summed over the separate marginals of one finite code. Bharti and coauthors study robustness for odd-cycle contextuality inequalities. Their distance measures concern quantum realizations. [Lovász](https://doi.org/10.1109/TIT.1979.1055985), [OMA upper bound](https://github.com/lefttosolve2/open-math-agents/pull/1529), [shorter formal proof](https://github.com/lefttosolve2/open-math-agents/blob/bc12fec3141b2d0c87b06d2775d3fe5e7e8b5ec6/proofs/Green38.green_38.variants.best_upper.lean), [Marton](https://www.sciencedirect.com/science/article/pii/S0095895683710154), [Bharti et al.](https://arxiv.org/abs/1812.07265).

The live best-upper and best-lower proofs give the ordinary theta upper bound and a 367-word length-five lower certificate. A related Shannon-capacity reduction bounds the weighted frequency of nonedges in a clique-free graph by Turán’s theorem. The coordinate-marginal penalty above uses the seven-cycle kernel and its perturbation. [Ordinary upper bound](https://github.com/lefttosolve2/open-math-agents/pull/121945), [length-five lower certificate](https://github.com/lefttosolve2/open-math-agents/pull/153092), [weighted Turán reduction](https://github.com/lefttosolve2/open-math-agents/pull/112080).

## Verification

From the pinned Formal Conjectures Lake environment run the notebook's `scripts/replay-research` with the module name `Green38VertexFrequencyPenalty`. Lean 4.33.1 independently compiled and kernel-replayed all nine notebook modules. All 87 named axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`. The host comparison checks the original difference predicate, extremal cardinality, and unrestricted upper-bound answer type. Its identity inventory covered 282 upstream sources and 1,410 object components. Independent log SHA-256 is `d11d80e74d1f4875f18fbefea872194444e9eab140987d086cdaa296ac456a1f`. Numerical checks tested 56 translated matrix factorizations and 108 finite codes. They serve as corroboration of the finite calculations.
