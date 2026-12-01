import Erdos478CyclotomicSumDegree
import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-! A single selected primitive root supplies all powers of the desired
order and increases the selected degree only by Euler's totient. -/
namespace Erdos478.CyclotomicWitness
open Finset Polynomial EffectiveResolvent
noncomputable section

def torsionPoint (m : ℕ) := Complex.exp (2*Real.pi*Complex.I/(m:ℂ))

theorem primitive_point {m : ℕ} (hm : 0 < m) : IsPrimitiveRoot (torsionPoint m) m :=
  Complex.isPrimitiveRoot_exp m hm.ne'

def integralPoint (m : ℕ) (hm : 0 < m) : integralClosure ℤ ℂ :=
  ⟨torsionPoint m,(primitive_point hm).isIntegral hm⟩

theorem primitive_integral {m : ℕ} (hm : 0 < m) : IsPrimitiveRoot (integralPoint m hm) m := by
  let j := (integralClosure ℤ ℂ).val
  exact IsPrimitiveRoot.of_map_of_injective (f:=j) (show IsPrimitiveRoot (j (integralPoint m hm)) m from primitive_point hm) Subtype.val_injective

theorem power_factors {R : Type*} [CommRing R] [IsDomain R] {m : ℕ} {ζ : R}
    (hm : 0 < m) (h : IsPrimitiveRoot ζ m) :
    (X^m-C 1 : R[X])=∏ i : Fin m,(X-C (ζ^i.val)) := by
  rw [Fin.prod_univ_eq_prod_range (fun i ↦ X-C (ζ^i))]
  simpa only [mul_one] using X_pow_sub_C_eq_prod h hm (one_pow m : (1:R)^m=1)

theorem marked_degree {m : ℕ} (hm : 0 < m) (z : ℂ) (hz : IsIntegral ℤ z) (M : ℤ) :
    (minpoly ℤ (z+(M:ℂ)*torsionPoint m)).natDegree≤(minpoly ℤ z).natDegree*m.totient := by
  have cut := single_coordinate_cost z (torsionPoint m) hz ((primitive_point hm).isIntegral hm) M
  rwa [←cyclotomic_eq_minpoly (primitive_point hm) hm,natDegree_cyclotomic] at cut

#print axioms torsionPoint
#print axioms primitive_point
#print axioms integralPoint
#print axioms primitive_integral
#print axioms power_factors
#print axioms marked_degree
end
end Erdos478.CyclotomicWitness
