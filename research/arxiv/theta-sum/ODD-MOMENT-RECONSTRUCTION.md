# Recovering the prime theta residual from odd row moments

## Kernel replay

Lean 4.33.1 checked 40 modules in fresh kernel processes, including every new proof, the pinned DeepMind statement, fifteen Wiener dependency modules and both documented bridges. For 427 unchanged notebook modules, the check reused independent kernel receipts after matching their sources, compiled objects and transitive imports. The closure covers 449 notebook sources and 1251 distinct axiom reports. Every report uses only a subset of `propext`, `Classical.choice` and `Quot.sound`.

For an even integer \(h\) with \(1\le h<p\), write \(y_h=S'(h,p)/p\) for the normalized canonical Hardy row. The cubic, fifth, and subsequent odd power sums through degree \(2k+1\), all taken at the same prime \(p\), predict \(S(p)/p\) with limiting prime mean-square error \(0<v_k\le Ck^{-1/33}\) for each \(k\ge2\). On the reduced class \(r\bmod q\) the class-normalized limiting error satisfies \(0<v_{k,q,r}\le\varphi(q)Ck^{-1/33}\). Every individual finite-order error law has a continuous strictly increasing CDF. The limit defining each \(v_k\) takes the prime cutoff to infinity at fixed \(k\). [Canonical odd powers](ThetaOddRowLatticePrediction.lean) · [Original sum and Hardy rows](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean) · [Source paper](https://doi.org/10.1007/s00025-025-02584-2)

More generally, fix \(d>0\). Write \(M_p(s)=\sum_h y_h|y_h|^s\), \(A(s)=\sum_{n\ge1,\ n\text{ odd}}n^{-1-s}\), and let \(D\) be the limiting prime mean of the residual \(S(p)/p-\frac12\log p\). The prediction is
\[
P_{k,d}(p)=\tfrac12\log p+D+
\sum_{j=1}^k(-1)^{j+1}\binom{k}{j}\bigl(M_p(jd)-A(jd)\bigr).
\]
Its limiting prime mean-square error is at most \(C_d k^{-2/(33d)}\). The class bound carries the factor \(\varphi(q)\). The constant is independent of \(k,q,r\). At \(d=2\), \(M_p(2j)=\sum_h y_h^{2j+1}\) exactly. The previous estimate \(O_k(d^{2k})\) fixes \(k\) as \(d\) decreases. [Prime risk and class laws](ThetaHardyLatticePrimes.lean) · [Fixed-order estimate](ARBITRARY-ORDER-HARDY-PREDICTIONS.md)

## Recovering the limit on profinite units

Let \(T_n\) be the product cutoff and \(Y\) its endpoint in Haar \(L^2\). In the binomial combination the multiplier of layer \(n\) is \(1-u_n^k\), where \(u_n=1-n^{-d}\). Summation by parts weights the cutoff errors by the positive increments \(u_{n+1}^k-u_n^k\). Split \(k=m+(k-m)\) with \(m=\lfloor k/2\rfloor\). Each increment is bounded by \(u_{n+1}^m\) times the sum of the increments of the two smaller powers. Those two sums each telescope to at most one. Multiplying the cutoff bound \(O(n^{-1/33})\) by \(u_{n+1}^m\) saves \(O_d(k^{-1/(33d)})\) in \(L^2\). [Increment estimate](ThetaHardyLatticeIncrements.lean) · [Power envelope](ThetaHardyLatticeEnvelope.lean) · [Haar norm bound](ThetaHardyFixedLatticeRate.lean)

For each fixed \(0<t<1/33\), a discrete derivative bound against the almost surely summable series \(\sum_n n^{-1+t}|T_n(x)-Y(x)|\) also bounds the full sequence of prediction errors by \(O_{d,t,x}(k^{-t/d})\) for Haar-almost every \(x\). The partial sums for each \(k\) converge in \(L^2\). Passing their pointwise bounds through an almost surely convergent subsequence for each \(k\) gives a common envelope for all \(k\). The complete array of limiting moments therefore determines the residual by a single Borel function. Its pushforward is the ordinary-prime limiting residual law. [Derivative bound](ThetaHardyLatticeSlope.lean) · [Full-sequence recovery](ThetaHardyLatticeAlmostSure.lean) · [Borel decoder and prime law](ThetaHardyLatticeDecoder.lean)

The actual countable array \((M_p(jd))_{j\ge1}\) and \(S(p)/p-\tfrac12\log p\) converge jointly in the product topology. Write \(K_d\) for the compact range of limiting moment arrays on the profinite units. The joint measure assigns probability one to the Borel decoder graph, and its topological support equals \(K_d\times\mathbb R\). Every open neighborhood of possible readings gives positive mass to every open residual interval. Consequently the decoder has no continuous version on the sequence space. [Joint prime-array law](ThetaHardyInfiniteLatticeLaw.lean) · [Local oscillation](ThetaFixedHardyLatticeReconstruction.lean)

The integer moments here are summed over rows at one prime and then used to predict its signed total. Liu and Zhang treated mean values of even powers of individual Hardy sums. Lägeler studied distribution questions for individual Hardy sums. The pinned positive-growth problem asks for a lower bound at every sufficiently large prime. The fixed-degree mean-square limits address its distributional side. [Liu–Zhang](https://doi.org/10.18910/10379) · [Lägeler](https://arxiv.org/abs/2207.04828) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/7589) · [Related OMA reduction](https://github.com/lefttosolve2/open-math-agents/pull/21388)

Fraser gives an asymptotic for the canonical sum on primes, and Matt Gaiser’s accepted OMA proof addresses the pinned eventual-growth statement. Here the data available to the predictor are the signed odd moments at the same prime. [Fraser](https://zenodo.org/records/23935368) · [Gaiser](https://github.com/lefttosolve2/open-math-agents/pull/84530)

## Ordinary-prime specialization

The main modules expose the progression Mangoldt hypothesis on the prime transfer. The following specialization supplies the independently replayed Wiener proof from the notebook's [prime-number-theorem bridge](NATURAL-PRIME-MEAN.md).

```lean
import ThetaFixedHardyLatticeReconstruction
import ThetaPNTCorollaries

/-! The Wiener progression theorem supplies the ordinary-prime instances. -/
noncomputable section
open Filter Topology MeasureTheory Set
namespace Arxiv.«2501.03234».ThetaFixedHardyLatticePNT
open ThetaOddRowLatticePrediction ThetaSmoothPredictionErrors ThetaDyadicLaw ThetaNaturalPrimeMeans
open ThetaHardyInfiniteLatticeLaw ThetaHardyLatticeDecoder ThetaProfiniteUnits ThetaCharacterPrimeMeans

theorem classes : ∃ C : ℝ,0<C ∧
    ∀ k : ℕ,2≤k → ∀ {q r : ℕ},0<q → r<q → r.Coprime q →
      ∃ (ν : ProbabilityMeasure ℝ) (v : ℝ),classLaw q r (error k) ν ∧ 0<v ∧
        v≤q.totient*(C*(k:ℝ)^(-(1/33:ℝ))) ∧
        Tendsto (progressionMean q r (fun p => error k p^2)) atTop (𝓝 v) :=
  ThetaOddRowLatticePrediction.classes ThetaPNTCorollaries.progression_mangoldt

theorem primes : ∃ C : ℝ,0<C ∧ ∀ k : ℕ,2≤k →
    ∃ v : ℝ,0<v ∧ v≤C*(k:ℝ)^(-(1/33:ℝ)) ∧
      Tendsto (primeMean (fun p => error k p^2)) atTop (𝓝 v) :=
  ThetaOddRowLatticePrediction.primes ThetaPNTCorollaries.progression_mangoldt

theorem graph :
    ∃ ν : ProbabilityMeasure (Series×ℝ),
      Tendsto (ThetaLiftedPrimeMeasures.empirical (fun p => (fun j => oddMoment j p,residual p)))
        atTop (𝓝 ν) ∧ (∀ᵐ z ∂(ν : Measure (Series×ℝ)),z.2=decode 2 z.1) ∧
      (ν : Measure (Series×ℝ)).support=range (readings 2) ×ˢ univ :=
  ThetaHardyInfiniteLatticeLaw.odd ThetaPNTCorollaries.progression_mangoldt

theorem oscillation {d : ℝ} (hd : 0<d)
    {U : Set Series} (hU : IsOpen U) (hne : ∃ x,readings d x∈U)
    {V : Set ℝ} (hV : IsOpen V) (hVne : V.Nonempty) :
    0<haar {x | readings d x∈U ∧ decode d (readings d x)∈V} :=
  ThetaFixedHardyLatticeReconstruction.oscillation ThetaPNTCorollaries.progression_mangoldt hd hU hne hV hVne

#print axioms classes
#print axioms primes
#print axioms graph
#print axioms oscillation
end Arxiv.«2501.03234».ThetaFixedHardyLatticePNT
```
