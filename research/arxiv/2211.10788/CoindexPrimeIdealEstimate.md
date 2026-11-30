# A prime ideal theorem for the Fibonacci coindex fields suffices for divisor density

Let \(U_r=2F_r+F_{r+2}\), the upper Lucas–Fibonacci sequence in the pinned declaration. For a prime \(p>11\), write \(z(p)\) for its Fibonacci entry point and \(I_p=(p-(5/p))/z(p)\), where \((5/p)\) is the Legendre symbol. For each odd \(q>1\), take the Dickson polynomial \(f_q=D_q(X,1)+3\). In the notebook's joint normal field the source roots are indexed by \(\mathbb Z/q\mathbb Z\). Let \(E_q\) be the field generated over \(\mathbb Q\) by roots with indices \(0,1\). [Prime coindex test](HosoyaCoindexSourceTests.lean) · [Canonical sequence and prime-value question](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean)

For \(d=q\varphi(q)\), the field \(E_q\) contains every source root, has degree \(d\), and satisfies
\[
  \log|\operatorname{disc} E_q|/d\ \le\ 2\log(64d).
\]
If \(p>11\) is prime and \(q\mid I_p\), there are exactly \(d\) prime ideals of \(E_q\) above \(p\), all of absolute norm \(p\). This holds for composite odd conductors as well. [Source field degree](HosoyaCoindexSourceFieldDegree.lean) · [Discriminant bound](HosoyaCoindexSourceFieldHeight.lean) · [Prime ideals above a full source prime](HosoyaCoindexDistinctPrimeIdeals.lean)

Let \(\psi_E(X)=\sum_{\mathrm N\mathfrak p^k\le X}\log \mathrm N\mathfrak p\), over nonzero prime ideals and positive integers \(k\). The analytic assumption at a natural sample \(X\ge100\) is
\[
 \psi_E(X)\le X+\sqrt X\left[
 \left(\frac{\log X}{2\pi}+2\right)\log|\operatorname{disc} E|
 +\left(\frac{(\log X)^2}{8\pi}+2\right)[E:\mathbb Q]\right].
\]
This is the upper inequality of Grenié and Molteni’s Corollary 1.2, which they prove under the generalized Riemann hypothesis for the Dedekind zeta function of \(E\). Lean takes the displayed inequality as input. Its Chebyshev sum uses exponents \(1\le k\le X\), a harmless finite truncation since a prime ideal has norm at least two. [Analytic assumption in Lean](HosoyaCoindexDedekindMass.lean.in) · [Grenié and Molteni, Corollary 1.2](https://arxiv.org/pdf/1312.4463#page=3)

For every odd \(1<q\le X\) at which the estimate holds for \(E_q\),
\[
 \#\{11<p\le X:p\text{ prime},\ q\mid I_p\}
 \le \frac{2X}{q\varphi(q)\log X}+43\sqrt X\log X.
\]
The proof first bounds the sum of \(\log p\) over these primes by \(\psi_{E_q}(X)/d\). Their degree-one prime ideals are disjoint across \(p\). At most \(\sqrt X\) rational primes are at most \(\sqrt X\), and each remaining prime contributes at least \(\frac12\log X\). The discriminant estimate gives \(\log|\operatorname{disc} E_q|\le6d\log X\) throughout the stated range. [Weighted ideal count](HosoyaCoindexPrimeIdealCount.lean.in) · [Explicit count](HosoyaCoindexEffectivePrimeCount.lean.in)

If the prime ideal estimate holds for all prime conductors \(q>11\) and all \(X\ge100\), the ordinary relative density among primes of those dividing at least one \(U_r\) is \((1573727/1569610)S\), with \(S\) Stephens’ constant. The earlier notebook theorem assumed a uniform estimate for rational primes satisfying the Fibonacci rank test. This result establishes that estimate from the indicated prime ideal inequalities. The classical conditional density and related GRH counting methods appear in Moree–Stevenhagen and Sanna. The canonical question whether infinitely many distinct \(U_r\) themselves are prime remains open. [Density implication](HosoyaCoindexPrimeIdealDensity.lean.in) · [Earlier rational prime bound](https://github.com/vincentkoc/solved-conjectures/pull/885) · [Fixed-conductor densities](https://github.com/vincentkoc/solved-conjectures/pull/916) · [Moree and Stevenhagen](https://arxiv.org/abs/math/9912253) · [Sanna](https://arxiv.org/abs/2212.06127)

## Two integral generators

The affine Galois action on a source index has the form \(i\mapsto b+ai\). Fixing indices \(0,1\) forces \(b=0\) and \(a=1\), so it fixes every source root. The index of the subgroup with those two coordinates fixed is \(q\varphi(q)\). If \(x,y\) are the two generators, the integral elements \(D_i(x,1)D_j(y,1)\) for \(0\le i,j<q\) span the field. The Dickson recurrence reduces multiplication by \(x,y\) back into this span. For a complex conjugate \(x=w+w^{-1}\), the relation \(w^q+w^{-q}=-3\) bounds both \(|w|^q\) and \(|w|^{-q}\) by four. Every displayed product therefore has absolute value at most 64 under every embedding. Select a rational basis from the products and bound its embedding determinant. The resulting integral lattice discriminant majorizes the absolute field discriminant. [Coordinate span](HosoyaCoindexTraceSpan.lean) · [Complex height](HosoyaCoindexDicksonHeights.lean) · [Embedding determinant](HosoyaCoindexArchimedeanDiscriminant.lean)

At a full source prime, reduction at any prime of the joint field gives \(q\) distinct roots, all from the prime field. The kernels obtained by restricting the \(q\varphi(q)\) affine motions to the integers of \(E_q\) are distinct. Equality of kernels would force both reduced generator coordinates to agree, since one can subtract their ordinary integer lifts. The fundamental identity for ramification and inertia then forces every prime above \(p\) to have norm \(p\). Direct modular recurrence checks for ten prime and composite odd conductors through 21 and all primes \(11<p\le1600\) gave 2,460 conductor–prime pairs. The Dickson full-fibre test and the Fibonacci entry-point test agreed on every pair, with 62 positive cases. [Residue coordinates](HosoyaCoindexReducedCoordinates.lean) · [Equality in the fundamental identity](HosoyaCoindexPrimeFibreMass.lean)

A clean build and independent kernel replay checked 310 notebook modules, 283 recursively resolved pinned Formal Conjectures sources and 58 named declarations. Of 1,101 axiom reports, eight were axiom-free. The remainder used only `propext`, `Classical.choice` and `Quot.sound`. The comparison unfolds the source field, the analytic assumption, the canonical prime-value formula and the divisor-count denominator. Searches of 29,398 Left to Solve rows, Open Math Agents, DeepMind and the personal notebook distinguished these moving-conductor inequalities from the existing fixed-conductor densities. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Statement pull request](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents)

## Replay

Use the pinned TauCeti and simultaneous-primitive-roots port and the separate Wiener input from the [unrestricted divisor-density replay](GlobalRankDivisorDensity.md#verification-and-replay). The independent run verified the 355-module port closure and the 15 Wiener/Architect source and object pairs. Run from the notebook after setting `FC`, `PORT_LEAN` and `WIENER_ROOT` as in that replay.

~~~sh
(cd "$PORT_LEAN" && lake build SimultaneousPrimitiveRoots.Hooley.GRHMain \
  TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PrimeIdealTheorem \
  TauCeti.NumberTheory.ArithmeticDirichletSeries.ResidueDegree.NaturalDensity)
snapshot=$(mktemp -d)
git archive HEAD scripts/replay-research research | tar -x -C "$snapshot"
topic="$snapshot/research/arxiv/2211.10788"
for name in \
  HosoyaGlobalRankDensity HosoyaGlobalRankRanges HosoyaGlobalRankTail \
  HosoyaInertOrdinary HosoyaInertRankWindow HosoyaRankProgressionSieve \
  HosoyaSplitDensityFromSourceBounds HosoyaSplitObstructionRanges HosoyaSplitOrdinaryDivisors \
  HosoyaSplitSourceTail HosoyaSplitTailProportion HosoyaTowerOrdinaryDensity \
  HosoyaCoindexDedekindMass HosoyaCoindexEffectivePrimeCount HosoyaCoindexPrimeIdealCount \
  HosoyaCoindexPrimeIdealDensity; do
  cp "$topic/$name.lean.in" "$topic/$name.lean"
done
adapter="$snapshot/research/erdos/478/Erdos478NaturalDensity.lean"
cp "$adapter.in" "$adapter"
(cd "$FC" && lake env sh -ec '
  export LEAN_PATH="$2:$1/.lake/build/lib/lean:$LEAN_PATH"
  export LEAN_SRC_PATH="$2:$1/vendor:$1/ported:$1:$LEAN_SRC_PATH"
  python3 "$3/scripts/replay-research" HosoyaCoindexPrimeIdealDensity
' sh "$PORT_LEAN" "$WIENER_ROOT" "$snapshot")
~~~

Codex assisted with the formalization.
