# Growing multiplicities for finite generalized Sidon sets

Let $R(g,N)$ be the largest size of a subset of $\{0,\ldots,N-1\}$ with at most $g$ **ordered** representations of any sum, including the diagonal. Let $\sigma$ be the supremum of $\int f$ over nonnegative integrable functions supported on $[0,1]$ whose autoconvolution exists and is at most one at every real point. Cilleruelo, Ruzsa and Vinuesa define these quantities in Definition 1.3 and equation (1), and prove the iterated lower and upper limits in Theorem 1.4. Translation between their interval $\{1,\ldots,N\}$ and ours shifts each sum by two. [Generalized Sidon sets, §§1, 5–7](https://matematicas.uam.es/~franciscojavier.cilleruelo/Papers/generalizados.pdf)

Given **only the lower half of their theorem**,
$$
\lim_{g\to\infty}\liminf_{N\to\infty}
\frac{R(g,N)}{\sqrt{gN}}=\sigma,
$$
`Green35Sidon.crv_joint_limit` proves that the same ratio tends to $\sigma$ for **every** pair of sequences with $g\to\infty$ and $N/g\to\infty$. The proof requires no rate for the iterated limit. The published lower limit is an explicit hypothesis in Lean. The uniform transfer, its converse in terms of fixed-cap lower bounds, and the finite upper bound below are kernel-checked. [Joint limit](Green35SidonJoint.lean) · [Theorem with the original pointwise constant](Green35SidonSource.lean)

## Finite transfer

Replace each $a\in A$ by $ka+\{0,\ldots,k-1\}$, with $k\ge1$. For each sum $z$, fixing the first low digit $i\le z$ leaves exactly the coarse sum fibre at $\lfloor(z-i)/k\rfloor$. At $z=kq+k-1$ all $k$ digits select the same fibre at $q$. Thus the ordered peak and the size both multiply by exactly $k$, including when the peak is attained at a diagonal. In particular $R(kg,kN)\ge kR(g,N)$. This is the discrete equal-cell refinement behind the interval model in Martin and O’Bryant. [Exact fibre and peak identities](Green35SidonBlocks.lean) · [Martin–O’Bryant, §3.1](https://arxiv.org/pdf/math/0410004)

For target cap $G$ and length $N$, choose a fixed good cap $g$, then $k=\lfloor G/g\rfloor$ and $n=\lfloor N/k\rfloor$. Both $k$ and $n$ grow. The block set fits the target budgets, and the two floor losses tend to zero uniformly once $G$ and $N/G$ are large. Conversely, if the uniform lower bound fails, selecting a counterexample with $G\ge j$ and $N/G\ge j$ gives a sparse sequence that violates convergence. [Uniform thresholds](Green35SidonSparseLimit.lean) · [Sequence characterization](Green35SidonJoint.lean)

## Pointwise, essential and unordered conventions

With $B=1/(\texttt{Green35.c}\;\top)$ in real normalization, the unconditional inequality is $R(g,N)^2\le BgN$ for every $g,N$. Squaring the indicator polynomial counts the ordered representations coefficient by coefficient. This specializes the polynomial upper bound used in §5 of Cilleruelo–Ruzsa–Vinuesa. The theorem `sigma_eq` proves $\sigma=\sqrt B$. For the lower comparison it constructs densities of any mass below $\sqrt B$ from the finite window profiles. These functions are square integrable, and their convolution integrals exist at every point. [Finite upper bound](Green35SidonGreenBound.lean) · [Pointwise constant](Green35SidonSource.lean) · [Pinned Green 35](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/35.lean)

The pinned `Erdos158.B2 g` counts pairs $a\le b$. A sum has at most one diagonal pair, so this predicate is equivalent to an ordered cap of $2g$. Consequently the largest finite set under the pinned predicate has limiting coefficient $\sqrt{2B}$ relative to $\sqrt{gN}$ under the same published input. The infinite-set question with fixed cap two remains open. [Diagonal identity and predicate equivalence](Green35SidonUnordered.lean) · [Pinned Erdős 158](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/158.lean)

## Replay

From the notebook, with `FC` set to the compatible Lean 4.33.1 checkout, run the root module.

```sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" Green35SidonSource)
```

The six new modules print 36 public axiom reports. An independent enumeration checked all subsets of eight successive integers under block widths one through seven, comparing all 116,480 sum counts with the two adjacent coarse fibres. The Left to Solve Erdős 158 entries concern infinite Sidon sets and a conditional reduction of the infinite problem. The DeepMind Erdős 863 proposal compares sum and difference caps at fixed multiplicity. Codex assisted with formalization. [Infinite Sidon result](https://github.com/lefttosolve2/open-math-agents/pull/27798) · [Erdős 158 reduction](https://github.com/lefttosolve2/open-math-agents/pull/20895) · [Erdős 863 proposal](https://github.com/google-deepmind/formal-conjectures/pull/6108)
