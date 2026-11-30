import Erdos478RealPolynomialPowerFibres
import Mathlib.FieldTheory.Minpoly.Field

/-! A degree bound uniform in the exponent and the coefficients of the polynomial. -/
namespace Erdos478.PolynomialErasures
open Polynomial LocalSpacing MultiplicativeErasures
noncomputable section

theorem polynomial_powered_endpoint_degree {K : Type*} [Field K] [Algebra ℚ K]
    {k r m : ℕ} (large : 6≤k) (positive : 0<m) (P : ℚ[X]) (deg : 0<P.natDegree) {x : K}
    (root : aeval x (translatedGap ℚ r k)=0) {g : ℚ[X]} (nonzero : g≠0)
    (relation : aeval ((aeval x P)^m) g=0) : k≤2*P.natDegree*g.natDegree := by
  have min : translatedGap ℚ r k=minpoly ℚ x :=
    minpoly.eq_of_irreducible_of_monic (translated_irreducible r (by omega)) root
      (translated_degree ℚ r (by omega)).monic
  have dv : translatedGap ℚ r k ∣ g.comp (P^m) := by
    rw [min]
    apply minpoly.dvd ℚ x
    simpa only [aeval_comp,map_pow] using relation
  let φ := algebraMap ℚ ℝ
  have mapped := map_dvd (Polynomial.mapRingHom φ) dv
  change (translatedGap ℚ r k).map φ ∣ (g.comp (P^m)).map φ at mapped
  have base : (translatedGap ℚ r k).map φ=translatedGap ℝ r k := by simp [translatedGap,φ]
  rw [base,Polynomial.map_comp,Polynomial.map_pow] at mapped
  obtain ⟨e,zeros⟩ := translated_real_root_embedding r k large
  have all (i : Fin k) : (g.map φ).IsRoot (((P.map φ).eval (e i))^m) := by
    have b := (zeros i).dvd mapped
    simpa only [IsRoot,eval_comp,eval_pow] using b
  have good : g.map φ≠0 := by simpa using nonzero
  have pd : 0<(P.map φ).natDegree := by simpa only [natDegree_map] using deg
  simpa only [natDegree_map] using real_polynomial_power_fibres e positive (P.map φ) (g.map φ) pd good all

theorem polynomial_powered_endpoint_minpoly {K : Type*} [Field K] [Algebra ℚ K]
    {k r m : ℕ} (large : 6≤k) (positive : 0<m) (P : ℚ[X]) (deg : 0<P.natDegree) {x : K}
    (root : aeval x (translatedGap ℚ r k)=0) :
    k≤2*P.natDegree*(minpoly ℚ ((aeval x P)^m)).natDegree := by
  have integral : IsIntegral ℚ x := ⟨_,(translated_degree ℚ r (by omega)).monic,root⟩
  have imageIntegral : IsIntegral ℚ (aeval x P) := by
    have le : Algebra.adjoin ℚ ({x} : Set K) ≤ integralClosure ℚ K :=
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr integral)
    exact le (Polynomial.aeval_mem_adjoin_singleton ℚ x)
  exact polynomial_powered_endpoint_degree large positive P deg root (minpoly.ne_zero (imageIntegral.pow m))
    (minpoly.aeval ℚ ((aeval x P)^m))

#print axioms polynomial_powered_endpoint_degree
#print axioms polynomial_powered_endpoint_minpoly
end
end Erdos478.PolynomialErasures
