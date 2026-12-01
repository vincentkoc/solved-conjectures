# Factorial deficits with prescribed divisibilities

Put \(D(p)=p-1-|\{j!\bmod p:1\le j<p\}|\). For every \(\varepsilon>0\) there is a constant \(c>0\) with the following property. For every sufficiently large \(X\), put \(T=\log\log X\) and \(s=cT/\log T\). For **each** integer \(1\le h\le \exp(s)\), at least \(\exp(\exp(s))\) primes \(p\le X\) simultaneously satisfy

- \(h\mid p-1\),
- \(2j\mid p-1\) for all positive integers \(j\le s\),
- \(4T\le D(p)(\log T-\log\log T+\log16-3+\varepsilon)\).

The counted set may depend on \(h\). There is also a constant \(c>0\), independent of the chosen positive integer \(h\), such that arbitrarily large primes satisfy the same two divisibility requirements and the same deficit bound with \(T=\log\log p\). These are absolute prime counts and cofinal subsequences. The pinned question asks for the limit of \((p-1-D(p))/p\) over all primes. [Uniform and prime-scale statements](Erdos478SimultaneousPeriodAbundance.lean) · [Pinned Erdős 478](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/478.lean)

## Preserving all factorial gaps

Keep the entire list of even falling-factorial polynomials for lengths \(2,4,\ldots,2n\). Its complete split, with distinct endpoints, guarantees \(n(n+1)\) missing residues. Adjoin one primitive \(h\)-th root of unity to the list of algebraic coordinates. For an integral \(z\) and integer \(M\), the degree of \(z+M\zeta_h\) is at most \(\varphi(h)\deg(z)\), by factoring a weighted resultant. Reducing the primitive coordinate to an integer gives all powers in the prime field. Away from the divisors of \(h\) they are distinct, so \(h\mid p-1\). The discriminant exclusions for the original factorial product still apply. [Degree bound](Erdos478CyclotomicSumDegree.lean) · [Primitive coordinate](Erdos478PrimitiveOrbitCoordinate.lean) · [Specialization](Erdos478MarkedReflectedSpecialization.lean) · [Multiplicative order](Erdos478CyclotomicReductionOrders.lean) · [Full gap count](Erdos478FullDeficitCongruences.lean)

At \(p=281\), the prescribed period \(140\) divides \(p-1=280\). The two-step descending product is \(1\bmod p\) exactly at the upper indices \(38,244\), and the four-step product exactly at \(117,123,161,167\). The six distinct endpoints give six forced repeats. Directly counting \(1!,\ldots,280!\bmod281\) gives 179 distinct residues and \(D(281)=101\).

For \(E_n=\prod_{i=1}^n 2^i i!\), the finite ceiling is \(2^{(2n+4)^{30}\varphi(h) E_n(L+1)}\). When \(n\ge1\) and \(1<h\le 2^{(2n+4)^4}\), more than \(2^L\) primes below or at this ceiling witness both complete splitting and \(h\mid p-1\). Splitting the bit budget between \(\varphi(h)\) and \(L\) makes the cutoff uniform in \(h\). Applying Chebyshev’s bound for \(\log\operatorname{lcm}(1,\ldots,k)\) to \(k=\lfloor2s\rfloor\) fits \(h\operatorname{lcm}(1,\ldots,k)\) inside the available range. The earlier growing-progression proof replaced some gap slots and supplied even orders only through \(j^4\le T/\log T\). [Word size](Erdos478CyclotomicWordHeight.lean) · [Avoidance](Erdos478CyclotomicBitBudget.lean) · [Finite counts](Erdos478EffectiveCongruencePrimes.lean) · [Common cutoff](Erdos478CommonPeriodCost.lean) · [Modulus interval](Erdos478DensePeriodInterval.lean) · [Earlier growing progression](MovingFactorialCongruences.md)

Banks, Luca, Shparlinski and Stichtenoth used consecutive-product roots to study factorial residues. Klurman and Munsch’s Theorem 3.1 bounds their mean missing-class count \(p-V(0,p-1)\) over primes up to \(X\) from below by a constant times \(\log\log X/\log\log\log X\). The present calculation concerns simultaneous congruences on an effective family of primes with many missing residues. [Banks et al.](https://journals.tubitak.gov.tr/math/vol29/iss2/6/) · [Klurman and Munsch](https://doi.org/10.5802/jtnb.974)

<details>
<summary>Lean certificate for the complete witness at 281</summary>

```lean
import Erdos478SimultaneousPeriodAbundance
/-! The full marked witness at the prime 281. -/
open Polynomial Finset Erdos478.EffectiveResolvent Erdos478.CyclotomicWitness
open scoped Polynomial BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option pp.fullNames true
namespace Erdos478.CyclotomicWitness

theorem modulus_140_at_281 : Witness 2 140 281 := by
  have : Fact (Nat.Prime 281) := ⟨by decide⟩
  let a : Fin 6 → ZMod 281 := ![38,244,117,123,161,167]
  have inj : Function.Injective a := by decide +revert
  have h : evenGapProduct (ZMod 281) (fun i : Fin 2 ↦ i.val+1) =
      ∏ i : Fin 6, (X-C (a i)) := by
    have hc : (281 : (ZMod 281)[X])=0 := CharP.cast_eq_zero _ 281
    norm_num [evenGapProduct, Fin.prod_univ_succ, a, descPochhammer_succ_right, Polynomial.C_ofNat]
    linear_combination (-12767339983+756981257*X-16549375*X^2+178929*X^3-1030*X^4+3*X^5)*hc
  refine ⟨⟨by decide, h ▸ Splits.prod (fun _ _ ↦ Splits.X_sub_C _), ?_, by decide⟩, by decide⟩
  rw [h]
  exact separable_prod_X_sub_C_iff.mpr inj

#print axioms modulus_140_at_281
end Erdos478.CyclotomicWitness
```

</details>

## Replay

From the pinned Formal Conjectures Lake environment pass `Erdos478SimultaneousPeriodAbundance` to the notebook’s `scripts/replay-research`. Lean 4.33.1 independently kernel-checked 81 modules and 101 import edges. All eleven new objects matched their development copies. The two compiler inventories and axiom audits agreed for 28 source-reported and 55 further compiler-owned declarations, 19 prerequisites and 14 typed scope comparisons. Three new declarations are axiom-free. The others use only `propext`, `Classical.choice` and `Quot.sound`. The separately compared canonical conjecture retains its existing placeholder. The finite certificate above also passed a separate kernel replay against those independent objects.