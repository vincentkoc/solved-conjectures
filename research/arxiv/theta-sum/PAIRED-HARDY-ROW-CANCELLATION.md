# Power-saving cancellation among large original Hardy rows

For every sufficiently large odd prime \(p\), there is an explicit set \(B_p\) of even indices in the canonical theta sum with the following property. Give each row any real correction \(F(h)\) with \(|F(h)|\le t\) and \(t^2\le p\). For every fixed \(\delta>0\),
\[
 \left|\sum_{h\in B_p}(S'(h,p)-F(h))\right|
 \le 164p^{15/16+\delta}.
\]
At the same primes, the sums of the positive and negative parts on \(B_p\) are each at least \(p(\log p)^2/16384\). The set is independent of \(F\). Taking \(F=0\) gives cancellation among the original integer rows themselves. Taking a signed even-continued-fraction prefix at each row gives the same saving for the overshoot, provided all depths have square at most \(p\). [Original-row transfer and separate masses](ThetaPairedRowExcision.lean) · [Absolute order of the full one-sided errors](SIGNED-ROW-TAIL-BALANCE.md) · [Pinned sum and row](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean)

## The complementary sum

Remove \(B_p\) and also the short rows \(h=p-(2j+1)\) for \(0\le j<\lfloor\sqrt p/2\rfloor\). The two sets are disjoint. Let \(C_p\) denote the remaining even indices and let \(U_p=\sum_{h\in C_p}S'(h,p)\). At every sufficiently large odd prime,
\[
 \left|S(p)-U_p-\tfrac14p\log p\right|\le3p+164p^{31/32}.
\]
In particular \(S(p)\le0\) forces \(U_p\le-\frac14p\log p+3p+164p^{31/32}\). The exact pinned growth conjecture is equivalent to \(U_p/p+\frac14\log p\to+\infty\) along the odd primes. For the signed ECF approximation \(A_t(h,p)\), OMA H3 is equivalent to the existence of \(C\ge0\) such that eventually at every odd prime, for all \(t^2\le p\),
\[
 \sum_{h\in C_p}\bigl(S'(h,p)-A_t(h,p)\bigr)
 \ge -\tfrac14p\log p-Cp .
\]
The signed contribution of the remaining indices is still open. OMA's earlier reduction already isolates a positive harmonic block of short odd parameters. The additional rows removed here lie farther than \(\lfloor\sqrt p\rfloor\) from both endpoints, and the estimates apply at every sufficiently large prime. [Complementary sum](ThetaComplementaryHardyRows.lean) · [Exact growth criterion](ThetaCoreGrowth.lean) · [OMA harmonic block](https://github.com/lefttosolve2/open-math-agents/pull/6519) · [Open H3 parent](https://github.com/lefttosolve2/open-math-agents/pull/21388)

## Kernel replay

Independent Lean 4.33.1 replay checked 91 modules, including the 69 notebook sources, the pinned DeepMind source, three external OMA modules and eighteen exact prefix adapters. All 257 distinct axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`.

## The paired rows

Put \(K=2\lfloor p^{1/8}\rfloor+1\) and \(M=\lfloor p^{1/16}\rfloor\). For every odd \(3\le b\le K\), every reduced \(0\le j<b\) and every \(M\le n<K\), set
\[
 x=2\bigl(n+1+\lfloor jp/(2b)\rfloor\bigr)+1-(j\bmod2).
\]
Select \(h=x\) for odd \(j\) and \(h=p-x\) for even \(j\). Pairing residue classes \(j\) and \(b-j\) selects opposite sides of the same rational point. The positive and negative corrected masses each differ from
\[
 \frac p4
 \left(\sum_{\substack{3\le b\le K\\b\ \mathrm{odd}}}\frac{\varphi(b)}{b^2}\right)
 \left(\sum_{M\le n<K}\frac1n\right)
\]
by at most \(82p^{15/16+\delta}\) eventually. In particular the two sides have the same finite main term. [Common term](ThetaPairedRowBand.lean) · [Uniform approximation](ThetaPairedRowMass.lean) · [Power saving](ThetaPairedBandSaving.lean)

Write \(u=bx-jp\). The common-grid parity identity gives the unoriented correlation at slope \(u/b\) with error at most \(ub+1\) against \(p/(ub)\). Each grid cell contains the expected number of samples to within one. Since \(2nb\le u\le(2n+3)b\), the two cusp orientations have the same approximation \(p/(2nb^2)\), with reciprocal error at most \(p/(n^2b^2)\). The reduced classes split evenly between parities. Summing the error over \(n\ge M\) saves a power while both main terms retain two harmonic factors. For \(b=1\) the independent estimate for each short odd parameter is \(|S'(p-a,p)-p/a|\le a+1\). [Grid error](ThetaRationalRowApproximation.lean) · [Orientation and reciprocal comparison](ThetaPairedHardyApproximation.lean) · [Short subtotal](ThetaShortHardySubtotal.lean)

The earlier rational-row result uses exact values in fixed congruence progressions. Liu and Zhang give the classical Farey approximation for this same Hardy row and study its even powers. Lägeler relates Hardy sums to continued fractions, and Liu studies short-interval averages with multiplicities. [Liu and Zhang, Lemma 5](https://www.i-repository.net/contents/osakacu/sugaku/111F0000002-04104-1.pdf#page=4) · The displayed band uses distinct rows at each fixed prime. [Earlier signed long rows](RATIONAL-ROWS.md) · [Lägeler](https://doi.org/10.1007/s12188-024-00283-3) · [Liu](https://www.emis.de/journals/AMAPN/vol28_1/28_01.pdf) · [Original paper](https://arxiv.org/abs/2501.03234)

## Exact source adapter

Run the focused notebook replay on `ThetaCoreGrowth`. Compile the immutable OMA parent, H1, H2 and the adapters through the preceding relative-balance note, then the single adapter below. [Source pins and previous adapter](SIGNED-ROW-TAIL-BALANCE.md) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/7589)

### ThetaCoreOvershootSource

```lean
import ThetaCoreGrowth
import ThetaEndpointBalance

/-! Comparison with the exact H3 predicate of the pinned external reduction. -/
namespace Arxiv.«2501.03234».ThetaCoreOvershootSource

theorem exact_H3 : OMA.R_Arxiv_2501_03234_conjecture_4_4_R1.H3 ↔ ThetaCoreGrowth.CoreOvershoot :=
  ThetaEndpointBalance.exact_H3.trans (ThetaRelativeOvershoot.iff_relative.symm.trans ThetaCoreGrowth.linear_iff)

#print axioms exact_H3
end Arxiv.«2501.03234».ThetaCoreOvershootSource
```
