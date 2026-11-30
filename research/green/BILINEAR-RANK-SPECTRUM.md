# The rank cost of a bilinear test in Green 55

Fix an odd prime $p$, write $m=r+s$, and identify $G=\mathbb F_p^{2m}$ with $V\times V$ for $V=\mathbb F_p^m$. Write $x=(u,z)$ and $y=(v,t)$. The phase $f(x,y)=e_p(u\cdot t)$ has modulus one and its diagonal box statistic in Green 55 is exactly one.

Allow all complex one-bounded functions $a(x),b(y),c(x-y)$ and every bilinear form $T:G\times G\to\mathbb F_p$ whose map $x\mapsto T(x,\cdot)$ has rank at most $r$. The largest squared absolute correlation of $f$ with $a(x)b(y)c(x-y)e_p(T(x,y))$ is **exactly $p^{-s}$**. The maximum is attained with all three factors unimodular. In particular, even at diagonal box statistic one, a fixed rank cap gives correlations tending to zero in this family. The pinned question allows unrestricted bilinear rank. [Green 55 at the campaign pin](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/55.lean)

The Lean declarations are `Green55SharpRankSpectrum.unit_score`, `Green55BoundedRankObstruction.exact_maximum` and `.escapes`. The last statement allows $r$ to vary arbitrarily while $s$ tends to infinity. The proofs use the host’s diagonal difference $f(x,y)\overline{f(x+h,y+h)}$, its fourth box power and its $x-y$ test convention.

## Upper bound

Set $D=|V|$. On changing from $(x,y)$ to $(y,x-y)$ and absorbing $e_p(v\cdot t)$ into the $y$ factor, the unnormalized rank-zero correlation becomes
\[
\sum_{w,v,t,h} A(v+w,t+h)B(v,t)C(w,h)e_p(t\cdot w).
\]
Take the unnormalized Fourier transform in the second coordinate of each array. Fourier inversion and the substitutions $w=i-j$, $v=j-k$ turn $D$ times the displayed sum into
\[
\sum_{i,j,k}\widehat A(i-k,i)\widehat B(j-k,-j)\widehat C(i-j,-i).
\]
Cauchy–Schwarz bounds this by the product of the three Hilbert–Schmidt norms. Parseval gives squared norm $D\sum |A|^2$ for the first matrix and similarly for the other two. A rank-$r$ correction has at most $p^r$ distinct rows. Split the first array by row, absorb its fixed character into the second array on each piece, then apply Cauchy–Schwarz across the pieces. Their squared norms sum to the original squared norm. Dividing by $|G|^2$ gives the upper bound $p^r/D$ for squared correlation. The partial Fourier calculation is a finite form of the Weyl-transform correspondence. [Gurevich and Hadani, *The geometric Weil representation*](https://people.math.wisc.edu/~sgurevich/Selecta.pdf)

## Attainment and relation to inverse results

Use $T$ to match the first $r$ coordinates of the dot product. On the remaining $s$ coordinates take $a$ and $b$ to be the quadratic phases with exponent $Q(z)=z\cdot z/2$, and $c=1$. The residual phase is $e_p(-Q(u_{\rm tail}-t_{\rm tail}))$. Its normalized mean has squared absolute value $p^{-s}$ by character orthogonality.

Wrigley’s preprint presents an unrestricted inverse theorem in the reflected $x+y$ convention. Its introduction gives an alternating phase on a plane that cannot be absorbed exactly into three unimodular one-variable factors. The result above evaluates the best one-bounded correlation for every intermediate rank in an explicit family. Open Math Agents’ reduction treats reciprocal thresholds and coordinates for the unrestricted test. [Wrigley, §1](https://hexagonmath.org/pdf/2611.00905v1) · [OMA reduction](https://github.com/lefttosolve2/open-math-agents/pull/71444) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1660) · [Left to Solve](https://lefttosolve.com/p/Green55.green_55)

## Verification

Lean 4.33.1 independently rebuilt and kernel-replayed all 15 notebook modules. All 71 named axiom reports matched on development objects, independent objects and the pinned host comparison. They used only axioms among `propext`, `Classical.choice` and `Quot.sound`. The comparison verified the diagonal box statistic, the exact normalized correlation and the quantifiers in `Green55.green_55`. The pinned inventory covered 282 upstream sources and 1,410 object components. Numerical checks exercised 27 sharp truncation cases for primes 3, 5 and 7, plus 16 complex matrix contractions.
