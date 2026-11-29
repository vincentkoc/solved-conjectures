# The sharp interval limit for generalized Sidon sets

Let $\beta_g(N)$ be the largest size of a subset of $\{0,\ldots,N-1\}$ for which each integer has at most $g$ ordered representations as a sum of two elements. A diagonal pair contributes one. Whenever $g\to\infty$ and $\lfloor N/g\rfloor\to\infty$,
$$
\frac{\beta_g(N)}{\sqrt{gN}}\longrightarrow \sigma.
$$
Here $\sigma$ is the supremum of $\int f$ over nonnegative integrable functions supported on $[0,1]$ whose autoconvolution is at most one at every point. The result includes caps growing arbitrarily slowly. Lean also proves that the inner $\liminf_N$ and $\limsup_N$ of the normalized maximum both tend to $\sigma$ as $g\to\infty$. These are Cilleruelo, Ruzsa and Vinuesa’s published Theorem 1.4, numbered 1.5 in the preprint. [Limit declarations](Green35SidonFullLimit.lean) · [Pointwise supremum and its identification](Green35SidonSource.lean) · [Published article](https://doi.org/10.1016/j.aim.2010.05.010) · [Preprint](https://arxiv.org/pdf/0909.5024#page=4)

For the unordered predicate `B2` of Erdős 158 the maximum is exactly $\beta_{2g}(N)$, so division by $\sqrt{gN}$ gives $\sqrt2\,\sigma$. For each target the unordered count is the ceiling of half its ordered count, since at most one diagonal pair is possible in the integers. Translation identifies the intervals starting at zero and at one. These statements concern finite maxima with a growing cap. The pinned Erdős problem asks about one infinite set at cap two. In Green 35 notation $\sigma^2=1/(\mathrm{Green35.c}\,\infty)$ under the notebook’s real normalization. Its numerical value remains open. Green 33 asks for coverage of every cyclic residue at near-minimal size, whereas the cyclic inputs here bound the number of representations from above. [Finite comparison with `Erdos158.B2`](Green35SidonJoint.lean) · [Pinned Erdős 158](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/158.lean) · [Pinned Green 35](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/35.lean) · [Pinned Green 33](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean)

## Cyclic construction

Cilleruelo, Ruzsa and Vinuesa’s Theorem 4.1 sends each $(x,y)\in A\subset(\mathbb Z/p)^2$ to the $s$ residues $x+p(j+sy)$ modulo $p^2s$, for $0\le j<s$. Lean proves a fibre identity for all positive $p,s$. At a target with digits $(a,c,b)$ set
$$
R_i=\{w\in A:(a,b-i)-w\in A\},\qquad i=0,1 .
$$
The ordered count equals
$$
c|R_0|+(s-1-c)|R_1|+
|\{w\in R_0:w_x\le a\}|+|\{w\in R_1:w_x>a\}|.
$$
The inequalities use the representatives in $[0,p)$. Thus the lift has size $s|A|$ and ordered cap $(s+1)g$ when the plane cap is $g$. [Digit subtraction](Green35SidonCyclicDigits.lean) · [Exact fibres, cardinality and cap](Green35SidonCyclicFibres.lean) · [Original projection](https://arxiv.org/pdf/0909.5024#page=10)

For each integer $L>0$, there is one cap $H>0$ such that every sufficiently large budget $X$ admits a modulus $q\le X$ and a set $C\subset\mathbb Z/q$ with
$$
q\ge\left(\frac{L}{L+1}\right)^2 X,\qquad
|C|^2\ge\left(\frac{L}{L+1}\right)^6 H X,\qquad
\max_z r_{C+C}(z)\le H .
$$
Choose a prime between $v$ and $2v$ by Bertrand’s postulate, where $v=\lfloor\sqrt X/(2L)\rfloor$. Then $u=\lfloor\sqrt X/p\rfloor$ lies between $L$ and $2L$. Use the square middle width $s=u^2$ and select the plane parameter $k$ with $uk$ fixed over these finitely many widths. Their common cap works for all large $X$. The modulus produced is $q=(up)^2$. [Uniform cyclic estimate](Green35SidonDenseModuli.lean) · [Prime-plane construction](Green35SidonSubleadingPlanes.lean)

## From cyclic sets to intervals

For an interval seed $A\subset[0,n)$ and a cyclic seed $C\subset\mathbb Z/q$, use $qA+C$ with the least nonnegative representatives of $C$. This set has $|A||C|$ elements in $[0,nq)$. Each ordered residue pair fixes the integer coarse sum, so the two representation caps multiply. This proves the pasting lemma used in §7 of Cilleruelo, Ruzsa and Vinuesa. [Pasting lemma](Green35SidonIntervalPasting.lean) · [Source, Lemma 7.1](https://arxiv.org/pdf/0909.5024#page=18)

Choose the interval seed once from the notebook’s above-logarithmic rounding theorem. Apply the uniform cyclic estimate at $X=\lfloor N/n\rfloor$. For each $0<c<\sigma^2$ this gives a single positive cap $h$ with $\beta_h(N)^2\ge c hN$ for every sufficiently large $N$. The earlier interval dilation lemma then extends this lower bound to every growing sparse cap. The analytic upper bound supplies the other inequality. [Interval seed](Green35SidonDirectLimit.lean) · [Fixed-cap lower bound](Green35SidonUniformTransfer.lean) · [Dilation and uniform thresholds](Green35SidonSparseLimit.lean) · [Upper bound](Green35SidonGreenBound.lean)

Independent finite enumeration checked the fibre identity at 46,740 targets, covering every plane subset for $p=1,2,3$ and $s=1,\ldots,4$. It checked the pasting estimate at 323,460 targets over all subset pairs for $1\le n\le5$, $1\le q\le6$, and the square-width inequalities on 316,744 budgets with $1\le L\le8$. The formal proofs quantify over the full ranges stated above.

Live issue and PR searches in DeepMind and Open Math Agents found no matching formalization under the author names, the cyclic projection or the generalized Sidon limit. The Left to Solve records for Green 35 and Erdős 158 concern their upstream declarations and steps. Codex assisted with the formalization.

To replay the 43-module dependency closure, start in the notebook checkout with the compatible Lean 4.33.1 environment and set `FC` to the Formal Conjectures checkout.

```sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" Green35SidonFullLimit)
```
