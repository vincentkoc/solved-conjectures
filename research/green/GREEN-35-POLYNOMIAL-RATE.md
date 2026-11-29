# Green 35 · Schinzel–Schmidt polynomial-square approximation

For every positive integer degree budget $m$, the polynomial ratio $A(m)$ of Schinzel and Schmidt satisfies
$$
 0\le B-A(m)\le\frac{2B}{\sqrt m+1}.
$$
Here $B$ is their continuous norm-ratio supremum. Thus $A(m)\to B$ with relative error $O(m^{-1/2})$. Theorem 1(iii) of their 2002 paper gives $A(m)>B(1-6m^{-1/3})$. The paper also records a smaller constant at the same exponent due to Kwapień. For example the present bound gives $A(10^6)\ge (999/1001)B$. The numerical value of $B$ remains open. [Every degree and the error bound](Green35PolynomialRate.lean) · [Schinzel–Schmidt, Theorem 1 and §3](https://www.impan.pl/shop/publication/transaction/download/product/82617)

## The quantities being compared

Let $Q$ range over all nonzero real polynomials of degree less than $m$ with nonnegative coefficients. Define $\lVert Q^2\rVert_1$ to be the sum of its absolute coefficients and $\lVert Q^2\rVert_\infty$ their maximum. Then
$$
 A(m)=\frac1m\sup_Q\frac{\lVert Q^2\rVert_1}{\lVert Q^2\rVert_\infty}.
$$
The formal definition uses $Q(1)^2$ in the numerator. `square_mass` proves the equality with the sum of absolute square coefficients. The upper bound uses the step density whose $i$th bin has mass $[X^i]Q/Q(1)$. Each single sum label carries exactly one coefficient of its normalized square. Centering the first box in the convolution bounds its essential supremum by $m\lVert Q^2\rVert_\infty/Q(1)^2$. [Polynomial ratio and numerator](Green35PolynomialRatio.lean) · [Histogram comparison](Green35PolynomialHistogram.lean)

The continuous comparison uses all nonnegative integrable $g$ supported in $[0,1]$ with positive integral. In Lean, `B_eq_supremum` identifies $B=1/c_\infty$ with the supremum of $\lVert g*g\rVert_1/\lVert g*g\rVert_\infty$, where $c_\infty$ is Green's literal unit-interval constant. The proof allows an infinite essential supremum and uses $\lVert g*g\rVert_1=(\int g)^2$ before scaling to unit mass. [Homogeneous continuous ratio](Green35PolynomialContinuousRatio.lean) · [Pinned Green 35](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/35.lean)

## The finite estimate

Take a probability vector $p_0,\dots,p_{n-1}$ with unit-interval window bound $M$. This means any $h$ consecutive integer sum labels receive ordered mass at most $(h+1)M/n$. The bin-mass argument of Cloninger and Steinerberger gives a finite infimum of feasible $M$ no larger than $c_\infty$. For $h\ge1$, set
$$
  P(X)=\sum_{i<n}p_iX^i,\quad U_h(X)=1+X+\dots+X^{h-1},\quad Q(X)=P(X)U_h(X)/h .
$$
Then $Q(1)=1$, its coefficients are nonnegative, and $\deg Q<n+h-1$. The coefficient of $X^k$ in $P^2U_h$ is precisely the ordered mass of $(k-h,k]$. Multiplication by the second copy of $U_h$ sums at most $h$ such window masses. Consequently $\lVert Q^2\rVert_\infty\le (h+1)M/(nh)$. This uses every coefficient, including both tails. [Window coefficient identity and smoothing](Green35PolynomialSmoothing.lean) · [Cloninger–Steinerberger's relaxation](https://arxiv.org/abs/1403.7988) · [Checked finite window comparison](GREEN-35-WINDOW-RELAXATION.md)

At the target budget $m=n+h-1$, taking the supremum over polynomials and the infimum over feasible $M$ gives the stronger finite statement
$$
 A(m)\ge \frac{nh}{m(h+1)}B .
$$
Choosing $h=\lceil\sqrt m\rceil$ leaves $n=m-h+1$ starting bins. The construction retains all mass within the target degree budget. The resulting lower factor is at least $(\sqrt m-1)/(\sqrt m+1)$. The section on discretization in Cilleruelo–Ruzsa–Vinuesa also uses local averaging in the passage from continuous densities to real coefficients. Their application then rounds coefficients to construct sets with bounded representation counts. The theorem here concerns the unrestricted nonnegative real coefficients from Schinzel–Schmidt. [Finite and optimized bounds](Green35PolynomialRate.lean) · [Cilleruelo–Ruzsa–Vinuesa, §§5–6](https://matematicas.uam.es/~franciscojavier.cilleruelo/Papers/generalizados.pdf)

## Verification

From the notebook with `FC` set to the pinned Lean 4.33.1 checkout, run the two root modules together. The second root checks the original homogeneous continuous ratio independently of the algebraic finite error estimate.

```sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" Green35PolynomialRate Green35PolynomialContinuousRatio)
```

The five new modules contain 28 public axiom reports. An independent exact-rational test enumerated all nonzero bin vectors in $\{0,1,3\}^n$ through $n=6$ and each width from $1$ to $n+2$. It checked 8,166 constructions, including all 137,382 square coefficients, the mass identity and the finite ratio bound. A separate rational check verified the rounded-width inequality at the first 20,000 degree budgets. The comparison in this note is with Theorem 1(iii) as published. Live searches covered DeepMind, the Left to Solve endpoint entries, Open Math Agents and the personal notebook. Codex assisted with formalization. [Left to Solve](https://lefttosolve.com/api/solved) · [Previous Green 35 window result](https://github.com/vincentkoc/solved-conjectures/pull/546)
