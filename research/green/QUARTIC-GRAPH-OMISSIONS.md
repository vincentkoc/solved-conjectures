# Quartic graph sums in binary fields

Let $K$ have $q=2^m$ elements, with $m$ odd. For each of $k$ polynomials of degree at most four, take the graph of its values in $K^2$ and add the graph to itself. Let $M$ count the points $(h,v)$ with $h\ne0$ missed by all $k$ sums. For fixed $k\ge1$ the least value of $M/[q(q-1)]$ tends to $2^{-k}$ as $m$ increases through odd degrees. A complete cover requires $k\ge\lfloor m/4\rfloor-2$. [Fixed-family limit](quartic-graph-omissions/Green51QuarticFixedFamilyLimit.lean) · [Cover size](quartic-graph-omissions/Green51QuarticLogarithmicCover.lean)

The lower bound for the omitted proportion is $2^{-k}-k/2^m-4/2^{\lfloor m/4\rfloor}$. When $1\le k\le m+1$, a cubic family from the earlier exact calculation attains an omitted proportion at most $2^{-k}$. The bound applies to any choices of the polynomials and their coefficients. [Finite polynomial estimate](quartic-graph-omissions/Green51QuarticPolynomialBudget.lean) · [Cubic minimum](ODD-CUBIC-OMISSION-SPECTRUM.md)

For a polynomial $dX^4+uX^3+bX^2+aX+z$ with $u\ne0$, change variables to $s=1/h$ and $t=v/h^3$. A missed target imposes the binary trace equation $\operatorname{Tr}((t+bs+as^2+d/s)/u)=0$. Summing additive characters over $t$ leaves Kloosterman sums in $s$. The elementary fourth-moment argument bounds each nontrivial sum in absolute value by $(3q^3)^{1/4}$. A polynomial with $u=0$ contributes at most one target for each nonzero $h$. The evaluation of the reciprocal-graph energy and scaling argument are formalized in the notebook. [Quartic trace equation](quartic-graph-omissions/Green51QuarticTraceObservations.lean) · [Fourth moment](quartic-graph-omissions/Green51ReciprocalFourthMoment.lean) · [Scaling](quartic-graph-omissions/Green51KloostermanScaling.lean) · [Kloosterman’s fourth-moment method](https://doi.org/10.1007/BF02564120)

Finite checks compared the trace tests to direct graph differences for 41,920 nonvertical targets across sampled families over fields of orders 8 and 32. The fourth moments were also checked over fields of orders 128 and 512.

Independent qualification checked 86 notebook source hashes and 89 kernel objects. There were 61 prior dependency-closed receipts and 28 fresh checks, including both pinned host modules and the literal comparison. The 16 new modules matched independently compiled objects byte for byte. All 36 new declarations and 373 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51QuarticFixedFamilyLimit
~~~
