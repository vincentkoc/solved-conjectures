import Erdos478RealRootPowerDegrees
import Mathlib.FieldTheory.Minpoly.Field

/-! No nonzero rational polynomial of degree below half the gap length
can annihilate a positive power of any characteristic-zero gap root. -/
namespace Erdos478.MultiplicativeErasures
open Polynomial LocalSpacing
noncomputable section

theorem powered_endpoint_degree {K : Type*} [Field K] [Algebra ℚ K]
    {k r m : ℕ} (large : 6≤k) (positive : 0<m) {x : K}
    (root : aeval x (translatedGap ℚ r k)=0) {g : ℚ[X]} (nonzero : g≠0)
    (relation : aeval (x^m) g=0) : k≤2*g.natDegree := by
  have min : translatedGap ℚ r k=minpoly ℚ x :=
    minpoly.eq_of_irreducible_of_monic (translated_irreducible r (by omega)) root
      (translated_degree ℚ r (by omega)).monic
  have dv : translatedGap ℚ r k ∣ g.comp (X^m) := by
    rw [min]
    apply minpoly.dvd ℚ x
    simpa only [aeval_comp,map_pow,aeval_X] using relation
  let φ := algebraMap ℚ ℝ
  have mapped := map_dvd (Polynomial.mapRingHom φ) dv
  change (translatedGap ℚ r k).map φ ∣ (g.comp (X^m)).map φ at mapped
  have base : (translatedGap ℚ r k).map φ=translatedGap ℝ r k := by simp [translatedGap,φ]
  rw [base,Polynomial.map_comp,Polynomial.map_pow,map_X] at mapped
  obtain ⟨e,zeros⟩ := translated_real_root_embedding r k large
  have all (i : Fin k) : (g.map φ).IsRoot ((e i)^m) := by
    have b := (zeros i).dvd mapped
    simpa only [IsRoot,eval_comp,eval_pow,eval_X] using b
  have good : g.map φ≠0 := by simpa using nonzero
  simpa only [natDegree_map] using degree_from_real_powers e positive (g.map φ) good all

theorem powered_endpoint_minpoly {K : Type*} [Field K] [Algebra ℚ K]
    {k r m : ℕ} (large : 6≤k) (positive : 0<m) {x : K}
    (root : aeval x (translatedGap ℚ r k)=0) :
    k≤2*(minpoly ℚ (x^m)).natDegree := by
  have integral : IsIntegral ℚ x := ⟨_,(translated_degree ℚ r (by omega)).monic,root⟩
  exact powered_endpoint_degree large positive root (minpoly.ne_zero (integral.pow m))
    (minpoly.aeval ℚ (x^m))

#print axioms powered_endpoint_degree
#print axioms powered_endpoint_minpoly
end
end Erdos478.MultiplicativeErasures
