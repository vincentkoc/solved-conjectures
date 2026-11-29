# The odd divisors of a period determine its theta prediction error

Fix \(m\ge1\). For the integer sum \(S(p)\) of Berndt, Bhat, Meyer, Xie and Zaharescu, let \(E(m)\) be the least limiting mean-square error of a real function \(g\) of period \(m\):
\[
 E(m)=\min_g\lim_{X\to\infty}\frac{1}{\pi(X)}
 \sum_{p\le X,\ p\ {\rm prime}}\left(\frac{S(p)}p-\frac{\log p}{2}-g(p)\right)^2.
\]
Every limit in this expression exists. A single absolute constant \(c>0\) works for every \(m\):
\[
 c\Delta(m)\le E(m)\le898560\Delta(m),\qquad
 \Delta(m)=\frac{\pi^2}{8}-\sum_{\substack{d\mid m\\d\ {\rm odd}}}\frac1{d^2}
          =\sum_{\substack{d\ {\rm odd}\\d\nmid m}}\frac1{d^2}.
\]
The class-mean predictor attains the minimum. The bounds determine its accuracy from the divisors of the specified period. Previous notebook results characterize which sequences of periods give vanishing absolute error and optimize the mean-square error under a budget \(m\le M\). The present theorem keeps each individual \(m\) fixed. Pointwise positivity and eventual lower growth at every prime remain open. [Optimality for the original sum](ThetaPeriodDeficit.lean) · [Definition and reciprocal-square identity](ThetaOddDivisorDeficit.lean) · [Earlier period criterion](MODEL-PERIODS.md) · [Optimal period budget](PERIOD-BUDGET.md) · [Pinned declarations](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean) · [Original paper, §3](https://arxiv.org/pdf/2501.03234v3#page=4)

There is also a consequence for pairs of nearby primes. At fixed \(m\), for \(X<p\le2X,\ p<r\le p+H,\ p\equiv r\bmod m\), the previous pair theorem identifies the limiting average of \((R(p)-R(r))^2\) with \(2E(m)\), where \(R(p)=S(p)/p-\log(p)/2\). Thus the same \(\Delta(m)\) measures their mean-square separation, with both bounds doubled. This consequence inherits the short-interval prime-distribution input and range \(X^\theta\le H\le X,\ 1/6<\theta\le1\) of the pair theorem. [Exact pair identity and its hypotheses](CONGRUENT-PRIME-SPREAD.md)

## Kernel replay

Independent Lean 4.33.1 replay checked 106 modules, including the 88 notebook sources, the pinned DeepMind source, 15 external modules and two PNT bridges. All 456 distinct axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`.

## Every large odd conductor contributes

Write \(C_\chi\) for the limiting Fourier coefficient indexed by the primitive character \(\chi\). At every sufficiently large odd conductor \(q\),
\[
 \sum_{\operatorname{cond}(\chi)=q}|C_\chi|^2\ge \frac1{32768q^2}.
\]
The earlier two-sided conductor tail used a subset of the odd conductors. The uniform lower estimate includes moduli with many small prime divisors. [Individual conductor bound](ThetaEveryConductorLower.lean) · [Earlier sharp tail](SHARP-CONDUCTOR-TAIL.md)

The proof bounds the first moment directly. If \(N^-(q)\) counts primitive odd characters, then for \(q\ge2\)
\[
 \left|\sum_{\chi\ {\rm primitive,\ odd}}L(1,\chi)-N^-(q)\right|
 \le 1+2(1+2\log q)\tau(q).
\]
Möbius inversion on conductors and parity projection reduce the truncated trace to the classes \(1,-1\bmod d\) for divisors \(d\mid q\). For odd \(q\), the exact count satisfies \(2N^-(q)=(\mu*\varphi)(q)-\mu(q)\), and \((\mu*\varphi)(q)\ge\varphi(q)^2/(2q)\). These bounds give a primitive odd fourth moment of at least \(\varphi(q)^2/(2048q)\) for all sufficiently large odd \(q\). The coefficient formula then gives the stated conductor estimate. Classical primitive-character moments have been studied independently, including Louboutin's work on the second moment. [First moment](ThetaPrimitiveFirstMoment.lean) · [Primitive count](ThetaPrimitiveOddCount.lean) · [Euler product](ThetaPrimitiveCountProduct.lean) · [Fourth moment](ThetaUniformPrimitiveFourth.lean) · [Louboutin, 1999](https://doi.org/10.3792/pjaa.75.143)

For the lower error bound, choose a fixed odd \(N\) above the conductor threshold. Each missing odd divisor \(d\nmid m\) gives a distinct missing conductor \(Nd\). Its contribution is at least \(1/(32768N^2d^2)\). For the upper bound, every missing odd conductor is divisible by some first missing prime power \(\ell^{v_\ell(m)+1}\). Summing the existing coefficient majorant over the multiples of those powers bounds the whole omitted mass by \(898560\Delta(m)\). [Lower estimate](ThetaPeriodDeficitLower.lean) · [Prime-power counting](ThetaArbitraryPeriodPowers.lean) · [Upper estimate](ThetaPeriodDeficitUpper.lean)

The open Hardy-row issue and the even-continued-fraction work address the pointwise sign or growth of the sum. This result concerns optimal prediction in natural prime mean square. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/7589) · [Even-continued-fraction reduction](https://github.com/lefttosolve2/open-math-agents/pull/21388)

## Prime number theorem input

The arithmetic trace bounds and the local conductor lower estimate have no prime-distribution hypothesis. For the prime-mean conclusions the notebook takes the fixed-progression prime number theorem as an explicit input. On the joint replay path, save the following as `ThetaPeriodDeficitPNT.lean` to specialize it to the checked PNT proof. The unconditional declaration reports `propext`, `Classical.choice` and `Quot.sound`. Codex assisted with the derivation and formalization. [PNT source and replay](NATURAL-PRIME-MEAN.md#joint-lean-replay)

```lean
import ThetaPeriodDeficit
import ThetaPNTCorollaries

/-! The fixed-period mean-square bound with the progression prime number theorem supplied. -/
namespace Arxiv.«2501.03234».ThetaPeriodDeficitPNT
open Filter Topology ThetaNaturalPrimeMeans ThetaPeriodMeans ThetaPeriodDeficit ThetaOddDivisorDeficit

theorem original :
    ∃ c : ℝ,0<c ∧ ∀ m : ℕ,0 < m → ∃ E : ℝ,
      c*gap m≤E ∧ E≤898560*gap m ∧
      (∃ g : ℕ → ℝ,OnMod m g ∧ Tendsto (primeMean (error g)) atTop (𝓝 E)) ∧
      ∀ g : ℕ → ℝ,OnMod m g → ∃ L : ℝ,E≤L ∧ Tendsto (primeMean (error g)) atTop (𝓝 L) :=
  ThetaPeriodDeficit.original ThetaPNTCorollaries.progression_mangoldt

#print axioms original
end Arxiv.«2501.03234».ThetaPeriodDeficitPNT
```
