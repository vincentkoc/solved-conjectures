# Short order intervals at each basis size

Let \(m=m(k)\) tend to infinity with \(m=o(\sqrt{k})\). Consider the \(m\) candidate cyclic orders
\[
   q_i=4\bigl(\lfloor k^2/8\rfloor-m+i\bigr),\qquad 0\le i<m .
\]
The fraction admitting a set of exactly \(k\) labels with \(A+A=\mathbb Z/q_i\mathbb Z\) tends to zero as \(k\to\infty\). These are consecutive multiples of four just below the counting bound. The denominator counts only the candidates in that interval, separately at each \(k\). [Cyclic order count and limit](Green33CyclicWindowDensity.lean)

At square sizes \(k=v^2\), allow every order and every finite abelian group. For \(m=m(v)\to\infty\) with \(m=o(v)\), take
\[
   q_i=\lfloor v^4/2\rfloor-m+i,\qquad 0\le i<m .
\]
The fraction of these orders for which **some** finite abelian group of order \(q_i\) has a full ordinary two-basis of size \(v^2\) tends to zero. All the listed orders are positive for sufficiently large indices. [Abelian order count and limit](Green33SquareWindowDensity.lean)

## An integral trace and a pointwise deficit

Write \(k=|A|\), \(g=k^2-2|G|\), and suppose \(A=c-A\). Allow \(h\) missing sums and set \(B=g+4h+4\). In an odd quotient \(K\) of order \(4d+3\) the centered real character coefficients \(x_i\), indexed by the nontrivial characters, satisfy \(\lvert x_i^2+x_{2i}-k\rvert\le B\). Doubling permutes these characters. At zero, Fourier inversion gives \(\sum_i x_i=|K|b_0-k\), where \(b_0\) is the size of the centered zero fiber. The reflection pairs all labels outside this fiber, so the trace is an even integer. [Centered character law](Green33CenteredCharacter.lean) · [Even trace](Green33EvenCenteredTrace.lean)

For an integer \(v\ge0\), write \(E=B+|k-v^2|\). When \(v\ge E+2\), the notebook's sign expansion gives signs \(\sigma_i\) with
\[
 \left|x_i-v\sigma_i+\tfrac12\sigma_i\sigma_{2i}\right|
 \le (E+2)/(2v).
\]
There are \(4d+2\) frequencies. The sum of the signs is even, and \(\sum_i\sigma_i\sigma_{2i}\equiv 4d+2\pmod 4\). Indeed, writing \(\sigma_i=1-2e_i\) and summing shows that the two linear terms have equal sums under doubling. Thus \(2\sum x_i-2v\sum\sigma_i+\sum\sigma_i\sigma_{2i}\) is two modulo four and has absolute value at least two. The triangle inequality gives \(2v\le (|K|-1)(E+2)\). The same bound holds directly when \(v<E+2\). [Sign expansion](Green33CoreSpectralSigns.lean) · [Correlation modulo four](Green33OddTraceParity.lean) · [Integer-square estimate](Green33TraceSquareObstruction.lean)

A prime factor \(p\equiv3\pmod4\) of an abelian group order gives a prime quotient. At every sufficiently large full basis, including the asymmetric case by the preceding order estimate, this yields
\[
  2v\le(p-1)\bigl(g+|k-v^2|+6\bigr)
\]
for every integer \(v\ge0\), uniformly in \(p\) and \(G\). At exact square sizes this forces \(g\ge2\sqrt{k}/(p-1)-6\). If \(G\) also surjects onto the cyclic group of order four, its order-four character instead supplies a square close to \(k\) or already forces a larger deficit. Every sufficiently large full basis then satisfies
\[
 g\ \ge\ \frac{\sqrt{k}}{p-1}-\frac{\sqrt[4]{k}}2-6 .
\]
The explicit order-twelve estimate in the preceding entry is slightly sharper when \(p=3\). [All-group prime bound](Green33PrimeSquareDistance.lean) · [Reflected mixed-quotient bound](Green33MixedQuotientTrace.lean) · [All full bases](Green33PrimeMixedTrace.lean) · [Order twelve](ORDER-TWELVE-GAP.md)

## Counting candidate orders

Fix \(\varepsilon>0\). The divergent reciprocal-prime sum in the class \(3\bmod4\) gives a finite set \(S\) of these primes with \(\varphi(P)/P\le\varepsilon/2\), where \(P=\prod_{p\in S}p\). Choose the common size cutoff and a sufficiently small positive coefficient for the interval width using the finitely many pointwise estimates. Every eligible order avoids every \(p\in S\) above that cutoff. In the multiple-of-four case the index \(q/4\) avoids the same odd primes. At most \((\lfloor m/P\rfloor+1)\varphi(P)\) of any \(m\) consecutive indices survive. The formal bounds hold uniformly in the starting point of the interval when the specified deficit budget is imposed. The two displayed choices of \(q_i\) make that budget automatic. [Prime supply](Green33PrimeDensitySieve.lean) · [Translated interval estimate](Green33TranslatedPrimeSieve.lean) · [Square-size windows](Green33SquareOrderWindows.lean) · [Order-four windows](Green33FourOrderWindows.lean)

Graham and Sloane's modular bases use the same ordinary convention. He and Zhou consider the related defect-one problem for diameter-two abelian Cayley graphs of even degree. The window results concern unbounded deficits below the indicated scale and arbitrary ordinary bases. The upstream Green 33 question permits relative error tending to zero along a subsequence, which these results leave open. [Graham and Sloane](https://doi.org/10.1137/0601045) · [He and Zhou](https://doi.org/10.1007/s10801-023-01241-7) · [Pinned Green 33 statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean#L43-L49) · [Statement issue](https://github.com/google-deepmind/formal-conjectures/issues/1589) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/3613)

Finite enumeration checked 10,819 reflected profiles in cyclic groups with quotients of orders 3, 7, 11, 15 and 19. These include 1,511 square sizes and 7,269 ambient orders indivisible by four. A joint Lean 4.33.1 replay rooted at **Green33SquareWindowDensity** and **Green33CyclicWindowDensity** checks 74 notebook modules. The twelve touched proof files include 17 axiom reports. Codex assisted with the formalization. [Replay instructions](../README.md#replay)
