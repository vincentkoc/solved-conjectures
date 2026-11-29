# Atomless limiting law of the signed prime theta residual

For the canonical integer theta sum, put \(R(p)=S(p)/p-\tfrac12\log p\). Its limiting law over the primes has no atoms. The same holds in **every fixed reduced residue class**, with the count normalized by the number of primes in that class. All these laws have strictly increasing continuous cumulative distribution functions. For each Borel set \(E\) with countable boundary, the relative frequency of \(R(p)\in E\) converges to the limiting mass of \(E\). This includes every interval with specified endpoints and each singleton. [Global law](ThetaAtomlessResidualLaw.lean) · [Progression laws and exact count](ThetaAtomlessClassLaws.lean) · [Pinned signed sum and conjectures](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean)

In each reduced class modulo \(2^k\), including \(1\bmod8\), the limiting fraction with \(R(p)>B\) is exactly \(1/2\), and the fraction with \(R(p)<B\) is also \(1/2\). Here \(B\) is the previously evaluated mean of \(R(p)\). The dyadic classes have the global law, reflection exchanges the two strict half-lines about \(B\), and the singleton \(\{B\}\) has mass zero. Setting \(k=0\) gives the all-prime case. Pointwise positivity of \(S(p)\) and absolute continuity of the residual law remain open here. [Dyadic median](ThetaPrimeResidualMedian.lean) · [Mean and reflection](PRIME-RESIDUAL-LAW.md) · [Original paper](https://arxiv.org/abs/2501.03234)

## Kernel replay

Independent Lean 4.33.1 replay checked 354 modules, including the 336 notebook sources, the pinned DeepMind source, 15 external modules and two PNT bridges. All 1005 distinct axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`.

## Cancellation over a moving prime

Let \(F\) represent the residual on the profinite unit group with Haar probability. For an odd prime \(\ell\) let \(t_\ell\) negate only the \(\ell\)-adic coordinate and write \(W_\ell=\ell(F-F\circ t_\ell)\). A fixed finite polynomial gives bounded real Gauss witnesses \(Z_\ell\), with \(\int W_\ell Z_\ell\ge1\) for all sufficiently large primes. Set \(U_\ell=W_\ell Z_\ell\). Its second Haar moment is bounded uniformly in large \(\ell\), using the variance at conductors divisible by \(\ell\) and the uniform bound for \(Z_\ell\). [Single-prime construction](DIFFUSE-PRIME-RESIDUAL-LAW.md) · [Uniform second moment](ThetaMovingPrimeProducts.lean) · [Positive integral](ThetaUniformAtomTests.lean)

For each fixed, real, periodic test \(g\) of unit mean zero, the ordinary average over primes \(\ell\le X\) of \(\int gU_\ell\) tends to zero. Expand \(g\) in unit characters. For a fixed primitive character \(\eta\) of conductor \(d>1\), the mixed conductor \(d\ell\) Gauss sum factors by CRT. In the contributing parity the moving factor contains the nonprincipal phase \(\eta^{-1}(\ell)\). The other mixed amplitude converges by uniform quadratic approximation with finite character polynomials. The fixed-progression PNT therefore kills each such term in the prime average. Primitive reduction and the parity identities cover all fixed nonprincipal modes. Finite character inversion gives the stated mean for \(g\). [Gauss tensor identity](ThetaCoprimeGaussPhase.lean) · [Mixed amplitude limit](ThetaMixedAmplitudeLimit.lean) · [All primitive modes](ThetaAllPrimitiveTwistCancellation.lean) · [Haar pairing](ThetaHaarMixedCovariance.lean)

If \(A=\{F=a\}\), its Haar indicator admits bounded finite-period approximants in \(L^1\). The translated copy of \(F\) has the same law and approaches \(F\) in probability. Hence the measure of \(A\cap\{F\circ t_\ell\ne F\}\) tends to zero. On the rest of \(A\), \(U_\ell\) vanishes. The uniform second moment gives \(\int 1_A U_\ell\to0\) and controls the error of replacing \(1_A\) by a bounded cylinder. If \(A\) had positive mass, centering that cylinder would give an eventually strictly negative test integral, since \(\int U_\ell\ge1\). This contradicts its zero prime mean. [Atom approximation](ThetaAtomEventCylinders.lean) · [Departure estimate](ThetaAtomDepartureTest.lean) · [Atomlessness](ThetaAtomlessHaarResidual.lean)

Conditioning Haar on a reduced residue class gives a measure absolutely continuous with respect to Haar. Pushing both measures forward by the same \(F\) transfers the singleton conclusion. The earlier full-support and weak-convergence theorems then give the CDF and prime-frequency conclusions by the portmanteau theorem. [Class law and full support](ThetaClassResidualLaws.lean) · [CDF proof](ThetaContinuousResidualCDF.lean)

## Sources and reproduction

The target in Berndt–Bhat–Meyer–Xie–Zaharescu is a signed double sum over all interior numerators. Lägeler obtains distribution results for individual Hardy sums. The variable here is the signed aggregate with prime denominator and the explicit centering above. The related DeepMind issue records reductions for the pinned conjectures. The ordinary notebook route uses the named fixed-progression prime number theorem hypothesis. The specialization below discharges it through the pinned Wiener proof. [Paper](https://arxiv.org/abs/2501.03234) · [Individual Hardy sums](https://arxiv.org/abs/2207.04828) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/7589) · [Wiener proof](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/PrimeNumberTheoremAnd/Wiener.lean)

```lean
import ThetaPrimeResidualMedian
import ThetaPNTCorollaries

/-! The canonical signed prime residual has an atomless full-support law globally and
in each fixed reduced residue class. Prime frequencies exist at all fixed interval endpoints. -/
namespace Arxiv.«2501.03234».ThetaAtomlessResidualPNT
open Filter Topology Set MeasureTheory ProbabilityTheory ThetaProfiniteUnits ThetaPrimeLaw
open ThetaCharacterPrimeMeans ThetaNaturalPrimeMeans ThetaDyadicLaw
noncomputable section

theorem original :
    ∃ ν : ProbabilityMeasure ℝ,
      Tendsto (empirical (fun p : ℕ => (S p:ℝ)/p-Real.log p/2)) atTop (𝓝 ν) ∧
      NullSingletonClass (ν : Measure ℝ) ∧ Continuous (cdf (ν : Measure ℝ)) ∧
      StrictMono (cdf (ν : Measure ℝ)) ∧
      (∀ E : Set ℝ,MeasurableSet E → (frontier E).Countable →
        Tendsto (ThetaAtomlessResidualLaw.frequency E) atTop (𝓝 ((ν : Measure ℝ).real E))) ∧
      (∀ a : ℝ,Tendsto (ThetaAtomlessResidualLaw.frequency {a}) atTop (𝓝 0)) := by
  have hAP : ProgressionMangoldt := ThetaPNTCorollaries.progression_mangoldt
  obtain ⟨ν,weak,atom,sets,single⟩ := ThetaAtomlessResidualLaw.original hAP
  obtain ⟨F,hF⟩ := exists_haar_representative hAP residual_approximable
  have eq : ν=haarLaw F := tendsto_nhds_unique weak (empirical_tendsto hAP hF)
  subst ν
  let inst : NullSingletonClass (haarLaw F : Measure ℝ) := atom
  have C := ThetaContinuousResidualCDF.original (haarLaw F : Measure ℝ)
    (fun y _ hd => ThetaFullResidualSupport.full_support hAP hF y hd)
  exact ⟨haarLaw F,weak,atom,C.1,C.2,sets,single⟩

theorem classes {q r : ℕ} (hq : 0 < q) (hr : r < q) (hu : r.Coprime q) :
    ∃ ν : ProbabilityMeasure ℝ,
      Tendsto (progressionLaw q r (fun p : ℕ => (S p:ℝ)/p-Real.log p/2)) atTop (𝓝 ν) ∧
      NullSingletonClass (ν : Measure ℝ) ∧ Continuous (cdf (ν : Measure ℝ)) ∧
      StrictMono (cdf (ν : Measure ℝ)) ∧
      (∀ E : Set ℝ,MeasurableSet E → (frontier E).Countable →
        Tendsto (ThetaAtomlessClassLaws.frequency q r E) atTop (𝓝 ((ν : Measure ℝ).real E))) :=
  ThetaAtomlessClassLaws.original ThetaPNTCorollaries.progression_mangoldt hq hr hu

theorem dyadic_median {k r : ℕ} (hr : r<2^k) (hu : r.Coprime (2^k)) :
    Tendsto (ThetaAtomlessClassLaws.frequency (2^k) r (Ioi ThetaDiagonalConstant.diagonalConstant)) atTop (𝓝 (1/2)) ∧
    Tendsto (ThetaAtomlessClassLaws.frequency (2^k) r (Iio ThetaDiagonalConstant.diagonalConstant)) atTop (𝓝 (1/2)) :=
  ThetaPrimeResidualMedian.original ThetaPNTCorollaries.progression_mangoldt hr hu

#print axioms dyadic_median
#print axioms original
#print axioms classes
end
end Arxiv.«2501.03234».ThetaAtomlessResidualPNT
```
