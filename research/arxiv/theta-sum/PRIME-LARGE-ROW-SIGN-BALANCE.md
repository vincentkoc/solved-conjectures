# Sign balance of large Hardy rows at prime denominators

## Kernel replay

Lean 4.33.1 checked 29 modules in fresh kernel processes, including every new proof and the pinned DeepMind statement. For 100 unchanged notebook modules, the check reused independent kernel receipts after matching their sources, compiled objects and transitive imports. The closure covers 128 notebook sources and 382 distinct axiom reports. Every report uses only a subset of `propext`, `Classical.choice` and `Quot.sound`.

Fix \(t>4\). For an odd prime \(p\), let \(A_t(p)\) consist of the even \(1\le h<p\) for which the canonical row \(s_h=S'(h,p)\) satisfies \(|s_h|>t\sqrt p\). For each \(\varepsilon>0\), at most \(O_{t,\varepsilon}(X/\log^2 X)\) primes \(p\le X\) have **either sign** more than or equal to \(\varepsilon\) away from one half in its share of the count or of the absolute mass of \(A_t(p)\). Dividing by \(\pi(X)\) gives relative prime density zero for these exceptions. The bound concerns one fixed threshold and tolerance at a time. [Exception count and prime normalization](ThetaHardyPrimeSignBalance.lean) · [Canonical definitions of \(S'\) and \(S\)](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean)

For either sign \(\sigma=\pm1\), the count of \(\sigma s_h>t\sqrt p\), divided by \(\sqrt p\log p\), tends to \(1/(2\pi^2t)\) in prime density. The sum of \(|s_h|\) over the same rows, divided by \(p\log^2p\), tends to \(1/(8\pi^2)\). Both limits use the same quantitative meaning of an exceptional set as the share theorem. Consequently,
\[
 \frac{1}{p\log^2p}\sum_{h\in A_t(p)}s_h\ \longrightarrow\ 0
\]
in prime density. For \(s\ge t\), among the rows of either given sign above \(t\sqrt p\), the fraction above \(s\sqrt p\) tends to \(t/s\). [Signed count](ThetaHardyPrimeBalancedCounts.lean) · [Signed absolute mass](ThetaHardyPrimeBalancedMass.lean) · [Cancellation and height law](ThetaHardyPrimeSignBalance.lean)

In every fixed reduced residue class, the balanced primes for which \(|S(p)/(p\log p)-1/2|<\delta\) have divergent reciprocal sum, for every \(\delta>0\). In particular, arbitrarily large primes \(p\equiv1\bmod 8\) simultaneously satisfy the two sign balances and \(S(p)>\tfrac14p\log p\). This uses the earlier aggregate theorem for \(S(p)\). Fraser gives the prime asymptotic for the total sum, and Matt Gaiser supplied the accepted OMA proof of the eventual-growth assertion in the pinned conjecture 4.4. [Progression theorem](ThetaHardyBalancedProgressions.lean) · [Earlier aggregate and progression estimates](ThetaPrimeProgressions.lean) · [Fraser](https://zenodo.org/records/23935368) · [Gaiser](https://github.com/lefttosolve2/open-math-agents/pull/84530)

## The moving hyperbola

The earlier square-root estimate identifies the actual signed counts, to \(o(\sqrt p\log p)\) accuracy at every odd prime, with reciprocal signs on primitive odd pairs \((u,b)\) satisfying \(ub\le H=\lfloor\sqrt p/t\rfloor\). It also gives the full absolute mass. To transfer a lower bound for the mass of a given sign, use the smaller cutoff \(\lfloor\sqrt p/(t+8)\rfloor\). Every such label maps to an actual row above the desired height. The loss in normalized first absolute moment tends to zero. Adding the opposite sign supplies the upper bound. [Earlier row identification](SQUARE-ROOT-HARDY-TAILS.md) · [Inner comparison](ThetaHardyInnerSignWindow.lean) · [Cutoff estimates](ThetaHardyModelScales.lean)

Write \(D_H(n)\) for the sum of the label signs and \(V_H(n)\) for the same sum with weight \(1/(ub)\). A complete-period covariance bound for the weighted rows is uniform in the numerator cutoff. Abel summation in the product \(ub\) transfers this to the unweighted count. On an incomplete interval the covariance of rows with periods \(d,e\) costs at most \(2de\) times the product of their two uniform bounds. Keeping the separate bounds inside the double sum gives
\[
 \sum_{n<X}|D_H(n)|^2\ll(X+H^2)H^2,\qquad
 \sum_{n<X}|V_H(n)|^2\ll X+(X+H^2)(1+\log H)^2 \quad(H\ge1).
\]
Both include the exceptional sign on the axis \(b=1\). [Period endpoints](ThetaHardyPeriodEndpoint.lean) · [Product summation](ThetaHardyLabelAbel.lean) · [Full moments](ThetaHardyChargeMoments.lean)

A fixed finite mesh controls every intermediate cutoff in a geometric block. The number of labels between \(jM\) and \((j+1)M\) is asymptotic to \(2M\log M/\pi^2\) for each fixed \(j\). Their reciprocal weights save another factor \(M\) when \(j\ge1\). Chebyshev's inequality on the mesh yields one exceptional set for all intermediate cutoffs. Summing its logarithmically weighted size over geometric blocks gives the bound for \(H=\lfloor\sqrt p/t\rfloor\) with the prime-counting denominator. [Simultaneous estimate](ThetaHardyMaximalCutoffs.lean) · [Geometric summation](ThetaHardyShellTransfer.lean) · [Moving signed estimate](ThetaHardyMovingCharge.lean)

## Comparison with related results

Liu and Zhang give an individual Hardy-sum estimate and even power means. Weixia Liu evaluates signed averages of the same Hardy sum sampled at \(2a\bar b\) on rectangular sets of pairs. Lägeler establishes uniform distribution modulo a fixed integer as the denominator varies. Here the sampling is by the real height of the original row at a given prime, and the exceptional denominators are counted relative to the primes. The formalization was assisted by Codex. [Liu–Zhang](https://www.i-repository.net/contents/osakacu/sugaku/111F0000002-04104-1.pdf) · [Weixia Liu, Theorem 1](https://www.emis.de/journals/AMAPN/vol28_1/28_01.pdf#page=2) · [Lägeler](https://arxiv.org/abs/2207.04828) · [Original problem](https://arxiv.org/abs/2501.03234) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/7589) · [OMA reduction](https://github.com/lefttosolve2/open-math-agents/pull/21388) · [Left to Solve](https://lefttosolve.com/api/solved)
