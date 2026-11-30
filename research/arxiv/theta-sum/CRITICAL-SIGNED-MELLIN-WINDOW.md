# The critical signed moment above square-root height

## Kernel replay

Lean 4.33.1 checked 8 modules in fresh kernel processes, including every new proof and the pinned DeepMind statement. For 218 unchanged notebook modules, independent kernel receipts matched their source bytes, compiled objects, and transitive imports. The closure covers 225 notebook sources and 568 distinct axiom reports. All reports use only a subset of `propext`, `Classical.choice`, and `Quot.sound`.

Let \(r_h=S'(h,p)\) be the integer Hardy row in the pinned theta sum and let \(H_p=\{h:1\le h<p,\ 2\mid h,\ \sqrt p<|r_h|\le p\}\). For fixed \(L\ge0\) and \(\varepsilon>0\), all but \(O_{L,\varepsilon}(X/\log^2 X)\) primes \(p\le X\) satisfy
\[
  \left|\frac{1}{p\log p}\sum_{h\in H_p}r_h |r_h|^{v/\log p}-F(v)\right|<\varepsilon
  \qquad (|v|\le L).
\]
The estimate is simultaneous across the full parameter interval. The coefficient is
\[
 F(v)=\frac12\int_{1/2}^1 e^{vt}\,dt
   =\begin{cases}(e^v-e^{v/2})/(2v)&v\ne0,\\1/4&v=0.\end{cases}
\]
Thus the signed moment of order \(1+v/\log p\) has a nonconstant limiting profile in the transition through order one. [Critical moment and explicit coefficient](ThetaHardyCriticalMellin.lean)

Include every even row by assigning the square-root weight to smaller rows. On the same good set and uniformly for the same \(v\), the limit of
\[
  \frac{1}{p\log p}\sum_{\substack{1\le h<p\\2\mid h}}
      r_h\max(\sqrt p,|r_h|)^{v/\log p}
\]
is \(F(v)+e^{v/2}/4\) to within \(\varepsilon\). At \(v=0\) this is the original \(S(p)/(p\log p)\), since the signed sum of the even rows is exactly \(S(p)\) at odd primes. The extra term represents the entire complementary signed mass placed at exponent \(1/2\). The unrestricted critical moment that weights small rows by their actual heights is a separate problem. Exceptional primes have finite reciprocal sum and the complementary primes have divergent reciprocal sum in each fixed reduced class. [Full clamped sum and exact decomposition](ThetaHardyCriticalFloor.lean) · [Simultaneous prime bound](ThetaHardyCriticalMomentLaw.lean)

## From signed intervals to weighted rows

Write \(x_h=\log|r_h|/\log p\) on \(H_p\). For any fixed \(K\ge0\), a single \(O_{K,\varepsilon}(X/\log^2X)\) exception bound covers every real differentiable test \(f\) with continuous derivative, \(|f(1/2)|\le K\), and \(|f'|\le K\) on \([1/2,1]\). The normalized signed sum of \(f(x_h)\) differs from \(\tfrac12\int_{1/2}^{1} f(t)\,dt\) by less than \(\varepsilon\). This allows the test to depend on the prime. [Uniform test theorem](ThetaHardyLogTestLaw.lean) · [Canonical rows and tail](ThetaHardyLogTestRows.lean)

An exact finite partial summation formula expresses the row sum as its total mass times \(f(1/2)\), plus the integral of its signed tail times \(f'\). If the normalized tail differs everywhere from \((1-t)/2\) by at most \(\delta\), the error is at most \(\delta(|f(1/2)|+\sup|f'|/2)\). The argument uses the signed tail directly. Taking \(f(t)=e^{vt}\) gives a uniform derivative bound through both signs of \(v\). [Finite identity](ThetaHardyLogHeightAbel.lean) · [Deterministic discrepancy bound](ThetaHardyLogTestBound.lean) · [Uniform logarithmic interval theorem](UNIFORM-LOG-HEIGHT-SPECTRUM.md)

Liu Huaning and Zhang Wenpeng study fixed even absolute power means of the same classical Hardy sum. Here the sign, the height restriction, and the order varying with \(p\) enter the statement. Fraser established the full aggregate asymptotic, and Matt Gaiser’s accepted OMA proof gives its eventual pointwise growth. [Fraser](https://zenodo.org/records/23935368) · [Gaiser](https://github.com/lefttosolve2/open-math-agents/pull/84530). The formalization was assisted by Codex. [Liu and Zhang, Proposition 3 and main theorem](https://www.i-repository.net/contents/osakacu/sugaku/111F0000002-04104-1.pdf#page=3) · [Original theta paper](https://arxiv.org/abs/2501.03234) · [Pinned DeepMind source](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean) · [DeepMind discussion](https://github.com/google-deepmind/formal-conjectures/issues/7589) · [Left to Solve](https://lefttosolve.com/api/solved)
