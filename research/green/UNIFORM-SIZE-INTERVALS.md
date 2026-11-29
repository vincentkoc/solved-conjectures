# Growing deficits at a fixed prime divisor

Fix an odd prime \(p\). Let \(N_{p,H}(b,V)\) count the distinct integers \(k\in[b,b+V)\) realized by a finite abelian group \(G\) and a set \(A\subseteq G\) with
\[
  A+A=G,\qquad |A|=k,\qquad p\mid |G|,\qquad k^2\le 2|G|+H .
\]
The full sumset permits equal summands. The group, order and basis may vary with \(k\). There is one constant \(C_p\) such that for **all** nonnegative \(H,b\) and positive \(V\),
\[
  N_{p,H}(b,V)\le C_p(H+1)\min\!\left\{\sqrt V,\ 1+\frac{V}{\sqrt{b+1}}\right\}.
\]
In particular, if \(H(V)=o(\sqrt V)\), the proportion of admissible sizes tends to zero along every sequence of starts \(b(V)\). When \(V^2\le b+1\), the interval contains at most \(2C_p(H+1)\) admissible sizes. Consequently, for windows eventually satisfying this last condition, even \(H(V)=o(V)\) gives density zero. [Prime-divisor estimate and limits](Green33GrowingPrimeWindows.lean)

## The two interval scales

The reflection and Fourier arguments give a constant \(L_p\) such that all admissible \(k\ge L_p(H+1)^2\) can be read from finitely many pairs \(T,U\in\mathbb C\) depending only on \(p\). For one such pair there are integers \(z,e\) with
\[
  k=\max\{0,\lfloor(\lvert z-U\rvert/\lvert T\rvert)^2\rfloor+e\},
  \qquad |e|\le 63(H+6)J+1,
\]
where \(J\) is the number of characters of \(\mathbb Z/p\mathbb Z\). The earlier Fourier encoding allowed its size cutoff to depend on the deficit. The explicit quadratic cutoff makes it possible to vary \(H\) with the window. [Uniform encoding](Green33AbelianBoundedDefect.lean) · [Earlier prefix bound](Green33AbelianDefectCounts.lean)

For fixed \(e\), two positive outputs in one interval give quadratic values differing by at most \(V+1\). On either side of \(\operatorname{Re}U\), factoring the difference of squares bounds the distance between their integer arguments by \(\lvert T\rvert\sqrt{V+1}\). If \(2(\lvert T\rvert^2(|e|+1)+(\operatorname{Im}U)^2)\le \lvert T\rvert^2(b+1)\) and \(T\ne0\), the same factorization improves the bound to \(2\lvert T\rvert(V+1)/\sqrt{b+1}\). When \(T=0\), each offset has only one possible output. [Width estimate](Green33QuadraticWindowWidths.lean) · [Integer count](Green33QuadraticTemplateCounts.lean) · [Outer annulus](Green33OuterAnnulus.lean)

The offset band contains \(O_p(H+1)\) integers. If the outer estimate fails somewhere in the band, then \(b+1=O_p(H+1)\) for the corresponding nonzero template. The trivial count \(V\) then satisfies the required outer bound. In the range below the quadratic cutoff there are at most \(\min(V,L_p(H+1)^2)\) hits, and a nonempty window there has \(\sqrt{b+1}=O_p(H+1)\). These bounds give the two scales with constants independent of \(H\). [Offset bands](Green33GrowingOffsetBands.lean) · [Initial range and finite unions](Green33GrowingIntervals.lean)

## At-most-size budgets, cyclic maxima and Lee covers

The same estimate holds if a basis may use at most \(k\) elements while the inequality is imposed on \(k\). A witness using strictly fewer elements forces \(2k\le H+3\) by the abelian order bound. For the ordinary cyclic maximum \(n_\delta(k)\) in the at-most-\(k\) convention, this bounds the budgets satisfying both \(p\mid n_\delta(k)\) and \(k^2\le2n_\delta(k)+H\). The proof includes the zero-maximum convention. [Budget and maximum theorems](Green33GrowingCyclicBudgets.lean) · [Graham and Sloane](https://doi.org/10.1137/0601045)

For radius-two Lee coverings by finite-index lattices in \(\mathbb Z^n\), count dimensions \(n\in[b,b+V)\) admitting a covering lattice whose index is divisible by \(p\) and at least \(2n^2+2n+1-t\). The same estimate holds with \(t+1\) in place of \(H+1\). The radius-one image in the quotient gives budget \(2n+1\) and deficit at most \(2t\), including perfect covers. [Lattice estimate](Green33GrowingLeeWindows.lean)

The unrestricted periodic-cover theorem applies when \(H\) is fixed. The growing-deficit estimate here requires a specified odd divisor of the witness order. Green 33 asks about relative error tending to zero and remains open. [Unrestricted bounded deficits](PERIODIC-DEFICITS.md) · [Pinned Green 33](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean#L43-L49) · [Statement issue](https://github.com/google-deepmind/formal-conjectures/issues/1589) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/3613)

Finite checks covered 4,320 translated templates, 900 rational-parameter windows and 1,512 additional growing-deficit windows. In the last group, direct generation and offset-distance membership gave the same 12,623 total hits, including 462 empty windows. The focused Lean 4.33.1 replay from **Green33GrowingLeeWindows** checks 82 notebook modules. The 12 touched proof files contain 22 axiom reports. Codex assisted with the formalization. [Replay instructions](../README.md#replay)
