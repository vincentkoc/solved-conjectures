# Prime and squarefree values of one more than a square

Fix integers $d>0$ and $a\ge0$. The indices $n$ for which $(dn+a)^2+1$ is prime have natural density zero. Those for which the same value is squarefree and nonprime have an explicit Euler-product density $D(d,a)$. Infinitude of prime values remains open. The pinned declaration asks whether the set of indices $n$ with $n^2+1$ prime is infinite. [Pinned declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/PrimesAndPerfectSquares.lean)

The ordinary squarefree density is

$$D=\prod_{p\equiv1\bmod4}(1-2/p^2)>8/9.$$

Even and odd inputs separately have this same density relative to their own progression. No square is $-1$ modulo 4, so the prime 2 removes no inputs. Estermann proved the classical squarefree asymptotic, Rudnick gives the product with this normalization, and Heath-Brown proves a stronger error estimate. [Estermann](https://doi.org/10.1007/BF01455836) · [Rudnick, equation (2.1)](https://www.math.tau.ac.il/~rudnick/courses/sieves2015/squarefrees.pdf) · [Heath-Brown](https://arxiv.org/abs/1010.6217)

Write $\rho(d,a;p)$ for the fraction of residues $n\bmod p^2$ satisfying $p^2\nmid(dn+a)^2+1$. Then

$$D(d,a)=D\prod_{p\mid d}\frac{\rho(d,a;p)}{\rho(1,0;p)}.$$

The density is positive exactly when no prime $p$ satisfies both $p^2\mid d$ and $p^2\mid a^2+1$. Such a square divides every value on the progression. For any fixed $K$, take $d=(\max(K,2))!$. Among the positive multiples $m=d(n+1)$, a fraction strictly greater than $8/9$ give squarefree composite $m^2+1$ whose prime factors all exceed $K$.

## Counting argument

* For $p\equiv1\bmod4$, the two roots of $x^2=-1$ modulo $p$ lift uniquely modulo $p^2$. For other primes there are no roots modulo $p^2$. The Chinese remainder theorem gives the exact fraction at each finite cutoff.
* Over $0\le n<N$, testing only prime squares with $p\le K$ overcounts the squarefree values by at most $2(dN+a)/K+2\pi(dN+a)$ when $K>0$. Counting all possible $x<dN+a$ with $p^2\mid x^2+1$ also bounds the progression $x=dn+a$. Chebyshev’s estimate makes the prime-counting term negligible after division by $N$. Exact rational arithmetic through 400 with a tail of $2/400$ certifies the lower bound $D>8/9$.
* To count prime values, sieve the original inputs modulo primes $p\equiv1\bmod4$ through $K$. Apart from at most $K$ small inputs, they must lie in a periodic set of fraction $\prod_{p\le K,\,p\equiv1(4)}(1-2/p)$. The reciprocal sum of these primes diverges, forcing the product to zero. The injection $n\mapsto dn+a$ transfers the estimate to each fixed progression. Removing the prime values then preserves its squarefree density. [Prime reciprocal divergence used in the proof](https://github.com/vincentkoc/solved-conjectures/blob/8d7b8465809115a2e0b4941bd8ba5a17e868d7e2/research/arxiv/theta-sum/ThetaPrimeProgressions.lean)

## Lean entry points

All declarations belong to `PrimesAndPerfectSquares.SquarefreeDensity`. The three main progression results and the definitional comparison `original_type` are in [NearSquareOriginal.lean](NearSquareOriginal.lean).

| Declaration | Scope |
| --- | --- |
| `prime_progression_zero` | Prime inputs have density zero on every fixed positive stride. |
| `squarefree_nonprime_density` | Exact limiting fraction of squarefree nonprime values on each progression. |
| `rough_squarefree_composite_density` | More than eight ninths of the indicated multiples give squarefree composites with no prime divisor through a fixed cutoff. |
| `progression_correction`, `density_pos_iff` | Finite correction to the ordinary product and exact fixed-square obstruction. |
| `ordinary_lower`, `even_odd_mass` | Certified ordinary lower bound and both parity classes. |
| `prime_count_sieve`, `truncation_error` | Finite inequalities before either limiting argument. |

Replay `NearSquareOriginal` with the [notebook runner](../../../scripts/replay-research) in the pinned Formal Conjectures Lake environment.

At the pinned revision the independent replay rebuilt both canonical hosts, fifteen existing theta modules, and the fourteen near-square modules. All 31 objects passed kernel replay. The 196 named axiom reports used only `propext`, `Classical.choice`, and `Quot.sound`. The OMA reduction studies infinitude among three residue-class quadratics. Its first implication and the density results here have different conclusions. [OMA reduction](https://github.com/lefttosolve2/open-math-agents/pull/132371) · [First implication](https://github.com/lefttosolve2/open-math-agents/pull/132669)
