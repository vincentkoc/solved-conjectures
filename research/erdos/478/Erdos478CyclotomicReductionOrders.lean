import Erdos478PrimitiveOrbitCoordinate

/-! If one primitive coordinate becomes an integer in a residue field, all
its powers do. The resulting factorization descends to the prime field. -/
namespace Erdos478.CyclotomicWitness
open Polynomial Finset PeriodWitness
noncomputable section

theorem reduced_order {S : Type*} [CommRing S] [IsDomain S] {m p : ℕ} [Fact p.Prime]
    (Q : Ideal S) [Q.IsMaximal] (hp : (p:S)∈Q) (hm : 0 < m) (away : ¬p∣m)
    (ζ : S) (primitive : IsPrimitiveRoot ζ m) (z : ℤ) (hit : ζ-(z:S)∈Q) : m∣p-1 := by
  classical
  let K := S ⧸ Q
  let : Field K := Ideal.Quotient.field Q
  let : CharP K p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    (by simpa using Ideal.Quotient.eq_zero_iff_mem.mpr hp)
  let ρ := Ideal.Quotient.mk Q
  let ι := ZMod.castHom (dvd_refl p) K
  have integer : ρ ζ=(z:K) := by
    simpa only [map_sub,map_intCast,sub_eq_zero] using Ideal.Quotient.eq_zero_iff_mem.mpr hit
  have lifts := congrArg (Polynomial.map ρ) (power_factors hm primitive)
  simp only [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_one,map_X,map_C,map_one,Polynomial.map_prod,map_pow,integer] at lifts
  have factor : (X^m-C 1 : (ZMod p)[X])=∏ i : Fin m,(X-C ((z:ZMod p)^i.val)) := by
    apply Polynomial.map_injective ι ι.injective
    simpa only [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_one,Polynomial.map_intCast,map_X,map_C,map_one,Polynomial.map_prod,map_pow,map_intCast] using lifts
  apply period_dvd hm away
  rw [factor]
  exact Splits.prod (fun _ _ ↦ Splits.X_sub_C _)

#print axioms reduced_order
end
end Erdos478.CyclotomicWitness
