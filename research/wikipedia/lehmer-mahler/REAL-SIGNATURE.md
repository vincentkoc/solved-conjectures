# Real roots of integer polynomials near Mahler measure one

Let $f\in\mathbb Z[X]$ have degree $d$ and let $r$ count its real complex roots with multiplicity. Assume $f(0)f(1)f(-1)\ne0$. If $r>0$, set $u=2^{1-d/r}$. In the pinned definition of Mahler measure, the bound is
$$
M(f)\ \ge\ \left(\frac{u+\sqrt{u^2+4}}2\right)^{r/2}.
$$
For $r=d>0$ this gives Schinzel’s bound $M(f)\ge ((1+\sqrt5)/2)^{d/2}$. Garza proved the signature-dependent bound for the minimal polynomial of an algebraic number. The proof here applies directly to an integer polynomial, including repeated factors and arbitrary leading coefficient. [Garza, Theorem 1](https://www.impan.pl/shop/en/publication/transaction/download/product/83776) · [Höhn’s proof and Schinzel attribution](https://www.math.ksu.edu/~gerald/papers/garza2.pdf)

For $r>0$ the proof also gives $r\,2^{-d/r}\le3\log M(f)$. Consequently, along every sequence satisfying the three nonvanishing conditions with $M(f_n)\to1$, both the weighted count $r_n2^{-d_n/r_n}$ and the fraction $r_n/d_n$ tend to zero. A zero real-root count contributes zero to each quantity, and the fraction at degree zero uses Lean’s convention $0/0=0$. Excluding the three specified roots matters. Multiplication by powers of $X$, $X-1$ or $X+1$ can increase the real-root count while preserving Mahler measure.

## Proof

For each complex root $z$, put $E=\max(1,|z|)$, $a=|z|/E^2$ and $b=|1-z^2|/E^2$. Then $0\le a\le1$, $0\le b\le2$, and $b=1-a^2$ on the real axis. Evaluation at $0,1,-1$ gives
$$
M^2\prod a=|\operatorname{lc}(f)f(0)|\ge1,\qquad
M^2\prod b=|f(1)f(-1)|\ge1 .
$$
The arithmetic–geometric mean inequality on the $r$ real roots gives $(\prod a)^{2/r}+(\prod b)^{1/r}\le1$ with both products now over those roots. Bounding the remaining factors by $1$ and $2$ yields $T^2\ge1+uT$ for $T=M^{2/r}$. Its positive root gives the stated bound.

Write $x=2^{-d/r}\le1/2$. The radical bound implies $(1+x)^{r/2}\le M$, and $\log(1+x)\ge x/(1+x)\ge2x/3$. This proves the weighted count estimate. If $r/d\ge\varepsilon>0$, then $r2^{-d/r}\ge2^{-1/\varepsilon}$. This excludes any subsequence of positive real-root fraction bounded away from zero when the measures tend to one.

## Relation to the pinned problem

The canonical declaration asks for $1<\mathrm{lehmerConstant}$, the infimum of all integer-polynomial measures strictly above one. Real roots can be absent, and a positive number of them can be sparse. The bound therefore gives a necessary condition on a sequence approaching the infimum at one. The pinned nonreciprocal and odd-coefficient variants impose different hypotheses. [Pinned Lehmer problem and variants](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/LehmerMahlerMeasureProblem.lean) · [Open Math Agents’ nonreciprocal proof](https://github.com/lefttosolve2/open-math-agents/pull/58325)

## Lean replay

In the namespace `LehmerMahlerMeasureProblem.RealRootBounds`, the main entry points are `garza`, `totally_real`, `signature_obstruction`, `signature_obstruction_tendsto` and `real_fraction_tendsto`. The last module checks the literal type of the canonical declaration. Independent elaboration and kernel replay at Formal Conjectures `f606af160664c5a10952e9a957b100a1cd45bbeb` with Lean 4.33.1 checked the canonical source and three notebook modules. All 17 named axiom reports use only `propext`, `Classical.choice` and `Quot.sound`.

From the notebook root, with `FC` set to the pinned checkout, run

```sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" MahlerRealSignatureBounds)
```
