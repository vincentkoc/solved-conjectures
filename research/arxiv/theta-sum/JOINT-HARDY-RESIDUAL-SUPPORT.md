# Joint support of the prime theta residual and signed Hardy moments

## Kernel replay

Lean 4.33.1 checked 184 modules in fresh kernel processes, including every new proof, the pinned DeepMind statement, fifteen Wiener dependency modules and both documented bridges. For 286 unchanged notebook modules, the check reused independent kernel receipts after matching their sources, compiled objects and transitive imports. The closure covers 452 notebook sources and 1263 distinct axiom reports. Every report uses only a subset of `propext`, `Classical.choice` and `Quot.sound`.

Fix any finite list of real degrees \(d_i>0\). At each odd prime \(p\), use the original residual \(R(p)=S(p)/p-\frac12\log p\) and the signed row moments \(M_p(d)=\sum_h y_h|y_h|^d\), where \(y_h=S'(h,p)/p\) and \(h\) runs over even interior numerators. For any fixed reduced class \(r\bmod q\), any open intervals \(I_i\), and any nonempty open interval \(J\), the relative frequency of primes satisfying all \(M_p(d_i)\in I_i\) and \(R(p)\in J\) has a limit. It is positive precisely when a profinite unit \(x\equiv r\bmod q\) satisfies all \(M_x(d_i)\in I_i\). Thus even after imposing these moment constraints, every residual interval still occurs. [Canonical sums](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean) · [Original paper](https://doi.org/10.1007/s00025-025-02584-2)

## The limiting measure

Write \(G=\widehat{\mathbb Z}^{\,\times}\) and let \(F\) be the Haar representative of the residual. Lift each prime \(p\) to a unit with residue \(p\bmod (p-1)!\). On every fixed factorial cylinder, the lift eventually gives the exact residue. The empirical measures of the pairs (lift, residual) converge weakly to the image of Haar probability under \(x\mapsto(x,F(x))\). This measure gives positive mass to every nonempty open subset of \(G\times\mathbb R\). Full support here describes open sets. The two components have the stated measurable functional relation.

The finite moment vector is continuous on the compact unit group. At a prime lift it approximates the actual vector of signed row moments with an error tending to zero. Consequently the joint law of residue, moment vector and residual has support exactly
\[
 \{(x\bmod q,(M_x(d_i))_i):x\in G\}\times\mathbb R .
\]
The relative frequency for any box with Borel factors of countable boundary equals \(\varphi(q)\) times its joint mass with residue \(r\). Atomlessness of each positive-degree marginal and of the residual handles every endpoint. The positivity criterion for open boxes uses this support description.

## Both extreme bands at every residual interval

For every \(\varepsilon>0\), all sufficiently small fixed \(d>0\), every reduced dyadic class, and every \(a<b\), each of the two simultaneous events
\[
 |d^2 M_p(d)\mp 1/\pi^2|<\varepsilon,\qquad a<R(p)<b
\]
has positive limiting frequency relative to that class. This includes \(p\equiv1\pmod8\). The exact limiting frequencies can depend on the band, class and residual interval. This concerns the centered fluctuation of the canonical sum. Gaiser's accepted proof treats the pinned degree-zero growth conjecture. Fraser derives a degree-zero asymptotic. The joint result identifies which residual intervals occur alongside specified positive-degree moments. [Gaiser](https://github.com/lefttosolve2/open-math-agents/pull/84530) · [Fraser](https://zenodo.org/records/23935368) · [DeepMind discussion](https://github.com/google-deepmind/formal-conjectures/issues/7589) · [Prior reduction](https://github.com/lefttosolve2/open-math-agents/pull/21388)

Liu and Zhang study even power means of individual Hardy sums. Lägeler studies the residue distribution of individual Hardy sums. The joint observable here samples a complete signed row statistic and the canonical double sum at the same prime. [Liu–Zhang](https://doi.org/10.18910/10379) · [Lägeler](https://arxiv.org/abs/2207.04828)

The source modules use the fixed-progression prime number theorem as a named hypothesis. The specialization below supplies it from the pinned Wiener proof. Codex assisted with the proof and formalization. [Arithmetic bridge](NATURAL-PRIME-MEAN.md) · [Wiener source](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/PrimeNumberTheoremAnd/Wiener.lean) · [Replay instructions](../../README.md)

```lean
import ThetaJointHardyCanonicalSupport
import ThetaPNTCorollaries

/-! Ordinary prime joint laws, including both sharp Hardy bands at every residual interval. -/
noncomputable section
open Filter Topology MeasureTheory Set
namespace Arxiv.«2501.03234».ThetaJointHardySupportPNT
open ThetaProfiniteUnits ThetaPrimeLaw ThetaNaturalPrimeMeans ThetaCharacterPrimeMeans
open ThetaJointHardyFrequencies ThetaJointHardyMomentLaw ThetaJointHardyBoxes ThetaFiniteHardyObservables
open ThetaHardyPowerFunction ThetaContinuousPrimeObservables
open ThetaHardyQuadraticPrimeBands ThetaHardySpecialDoubleResidues

theorem graph :
    ∃ F : G →₁[haar] ℝ, Represents residual F ∧
      Tendsto ThetaLiftedPrimeMeasures.joint atTop (𝓝 (ThetaResidualHaarGraph.graph F)) ∧
      ∀ W : Set (G×ℝ), IsOpen W → W.Nonempty → 0<(ThetaResidualHaarGraph.graph F : Measure (G×ℝ)) W :=
  ThetaJointHardyCanonicalSupport.graph ThetaPNTCorollaries.progression_mangoldt

theorem boxes {k q r : ℕ} (hq : 0<q) (hr : r<q) (hu : r.Coprime q)
    {D : Fin k → ℝ} (hD : ∀ i,0<D i) :
    ∃ ν : ProbabilityMeasure (Space k), Tendsto (ThetaLiftedPrimeMeasures.empirical (values q D)) atTop (𝓝 ν) ∧
      (ν : Measure (Space k)).support=range (model q D) ×ˢ univ ∧
      ∀ (I : Fin k → Set ℝ) (J : Set ℝ), (∀ i,IsOpen (I i)) → IsOpen J →
        (∀ i,(frontier (I i)).Countable) → (frontier J).Countable →
        Tendsto (fraction q r D I J) atTop (𝓝 ((q.totient:ℝ)*(ν : Measure (Space k)).real (box r I J))) ∧
        (0<(q.totient:ℝ)*(ν : Measure (Space k)).real (box r I J) ↔
          J.Nonempty ∧ ∃ x : G,code q x=r ∧ ∀ i,mark (D i) x∈I i) :=
  ThetaJointHardyCanonicalSupport.boxes ThetaPNTCorollaries.progression_mangoldt hq hr hu hD

theorem extremes {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ {k r : ℕ}, r.Coprime (2^k) → r<2^k →
      ∀ a b : ℝ,a<b → ∃ A B : ℝ,0<A ∧ 0<B ∧
        Tendsto (ThetaJointPrimeExcursions.frequency (2^k) r d (band d constant ε) (Ioo a b)) atTop (𝓝 A) ∧
        Tendsto (ThetaJointPrimeExcursions.frequency (2^k) r d (band d (-constant) ε) (Ioo a b)) atTop (𝓝 B) :=
  ThetaJointPrimeExcursions.original ThetaPNTCorollaries.progression_mangoldt hε

#print axioms graph
#print axioms boxes
#print axioms extremes
end Arxiv.«2501.03234».ThetaJointHardySupportPNT
```
