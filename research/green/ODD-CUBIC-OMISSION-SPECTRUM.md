# Cubic graph sumsets in odd field degree

Let $K$ be the field of order $q=2^m$, with $m$ odd. For $1\le k\le m+1$, the minimum number of points $(h,v)$ with $h\ne0$ missed by $k$ graph sumsets is
\[
(2^{m-k+1}-1)2^{m-1}=\frac{q^2}{2^k}-\frac q2,
\]
where each graph is that of a univariate polynomial in $K[X]$ of degree at most three. Thus the first family size that covers every nonvertical point is $m+1$. The degree bound includes quadratics, affine maps and constants. For $q=8$ the successive minima are $28,12,4,0$. [Polynomial minimum and cover criterion](odd-cubic-omission-spectrum/Green51OddPolynomialCoverSpectrum.lean)

For $P(x)=u x^3+b x^2+a x+z$ with $u\ne0$, membership of $(h,v)$ in the graph sumset asks for $P(x)+P(x+h)=v$. Substitute $x=h y$, $s=1/h$ and $t=v/h^3$. In odd extension degree the absolute trace of $1$ is $1$, so the target is missed precisely when $\operatorname{Tr}((t+b s+a s^2)/u)=0$. This calculation uses the classical derivative of the Gold cubic and the trace criterion for $y^2+y$. [Bending and Fon-Der-Flaass on cubic derivatives](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v5i1r34) · [Trace calculation](odd-cubic-omission-spectrum/Green51OddCubicPhase.lean) · [Change of coordinates](odd-cubic-omission-spectrum/Green51CubicOmissionCoordinates.lean)

If $p$ of the polynomials have nonzero cubic coefficient, their common failures before removing $s=0$ form the kernel of $p$ binary linear equations on $2m$ coordinates. When $p>0$, the section at $s=0$ has at most $q/2$ elements. Each remaining polynomial represents at most one target per nonzero horizontal coordinate. These estimates give the lower bound for $k\le m$. When $p=0$ the row count alone suffices. [Kernel count](odd-cubic-omission-spectrum/Green51CubicTraceKernel.lean) · [Lower-degree graph bounds](odd-cubic-omission-spectrum/Green51VanishingCubicRows.lean) · [Combined lower bound](odd-cubic-omission-spectrum/Green51CubicDegreeBudget.lean)

Take $x^3$ and the $k-1$ quadratic shears $x^3+b_i x^2$ with the $b_i$ independent over the binary field. Their simultaneous misses satisfy $\operatorname{Tr}(t)=0$ and $\operatorname{Tr}(b_i s)=0$ for every $i$, with $s\ne0$. The two choices have $q/2$ and $2^{m-k+1}-1$ possibilities, respectively. [Attaining family](odd-cubic-omission-spectrum/Green51QuadraticShearAttainment.lean)

Alon considered the complement of a punctured subspace as an obstruction to representation by one sumset. The preceding notebook entry covers it by four unrestricted graph sumsets for $m\ge2$ and by three in even degree. The present minimum concerns ordinary univariate polynomials through degree three in odd field degree. The canonical Green 51 problem remains open. [Alon, §4](https://web.math.princeton.edu/~nalon/PDFS/sumset.pdf) · [Unrestricted graph covers](PUNCTURED-SUBSPACE-UNIONS.md) · [Canonical Green 51 statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/51.lean)

Finite checks over the field of order eight exhaust 288,100 families of distinct graph-sumset masks of sizes one through three. The shear construction also gives the stated count at every family size in odd extension degrees one, three, five and seven.

Independent qualification checked 70 notebook source hashes and 73 kernel objects. There were 0 prior dependency-closed receipts and 73 fresh checks, including both pinned host modules and the literal comparison. The 7 new modules matched independently compiled objects byte for byte. All 19 new declarations and 337 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51OddPolynomialCoverSpectrum
~~~
