# A finite moment test for microscopic weightings

Let $X$ be a finite metric space with $n$ points, and put $Z(t)_{xy}=\exp(-t\,d(x,y))$. For each permutation $\sigma$ of $X$, form the two frequencies
$$
\lambda_\sigma=-\sum_{x\in X}d(\sigma x,x),\qquad
\lambda_{\sigma,i}=-\sum_{x\ne i}d(\sigma x,x).
$$
Write $D_j=\sum_\sigma\operatorname{sgn}(\sigma)\lambda_\sigma^j$ and $C_{i,j}=\sum_\sigma\operatorname{sgn}(\sigma)\lambda_{\sigma,i}^j$, with the usual convention $u^0=1$. The first $k$ with $D_k\ne0$ satisfies $k<n!$. The pinned weighting $Z(t)^{-1}\mathbf 1$ has a limit as $t\downarrow0$ **if and only if** $C_{i,j}=0$ for every $i\in X$ and $0\le j<k$. When the test succeeds, its limiting weight at $i$ is $C_{i,k}/D_k$. This is a finite criterion in exact real arithmetic. [Criterion and limit](MicroscopicWeightingCriterion.lean)

If the test fails, choose a failing column and its first nonvanishing moment at $j<k$. The corresponding weight has a pole of order $k-j$, with
$$
\lim_{t\downarrow0} t^{k-j}\bigl(Z(t)^{-1}\mathbf 1\bigr)_i
 = \frac{C_{i,j}/j!}{D_k/k!}\ne0 .
$$
The proof gives the scaling directly for the original coordinate. [Pole theorem](MicroscopicWeightingCriterion.lean) · [One-sided analytic quotient](MicroscopicTaylorQuotient.lean)

## Why the test terminates

The determinant expansion gives $D_j=(\det Z)^{(j)}(0)$. The identity permutation contributes frequency zero with coefficient one. Each other permutation moves at least one point, so its frequency is strictly negative. For a signed sum with one isolated frequency $z$ of nonzero coefficient and $r$ other terms, some moment of degree at most $r$ is nonzero. To see this, eliminate a competing frequency $y$ by replacing consecutive moments $M_\ell,M_{\ell+1}$ by $M_{\ell+1}-yM_\ell$. This kills its term and preserves the distinguished coefficient multiplied by $z-y$. Induction permits repeated competing frequencies. Here $r=n!-1$. [Moment elimination](MicroscopicExponentialMoments.lean) · [Actual determinant derivatives](MicroscopicDeterminantMoments.lean)

Replacing column $i$ by ones deletes its distance contribution from every summand in the determinant. Cramer’s rule expresses the $i$th weight as that determinant divided by $\det Z(t)$. The numerator’s derivatives at zero are therefore exactly $C_{i,j}$. Factoring the leading powers of $t$ gives the criterion, ratio and pole. [Cramer numerator](MicroscopicCramerMoments.lean)

## Source and replay

Emily Roff and Simon Willerton introduced microscopic weightings. Their Theorems 3.1 and 3.8 relate them to gaugings and give an existence result for invertible distance matrices. Kenta Kitamura’s ten-point counterexample refutes the proposed equivalence with finite concentration for all finite metric spaces. The pinned DeepMind declaration states this refutation, and `source_statement` checks its type by reflexivity. The moment criterion decides existence for the given distance matrix, including the singular case. [Roff and Willerton](https://arxiv.org/abs/2607.05349) · [Kitamura’s counterexample](https://github.com/KitaKen1/microscopic-weighting-counterexample/blob/eff8979/lean/MicroscopicWeightingCounterexampleFC.lean) · [Pinned definitions and statements](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2607.05349/MicroscopicWeighting.lean)

From the pinned Formal Conjectures Lake environment, with `runner` the path to this notebook’s `scripts/replay-research`, run

```sh
lake env python3 "$runner" MicroscopicWeightingCriterion
```

The independent replay rebuilt the DeepMind module and five proof modules. All 18 named axiom reports use only `propext`, `Classical.choice` and `Quot.sound`.
