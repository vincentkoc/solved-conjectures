import CunninghamJonesLocalResidueEvaluation
import CunninghamJonesFiniteBlockCorrespondence

/-! Exact radius of the nontrivial odd-order residue classes of the finite Jones family. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial UniqueFactorizationMonoid
open scoped Polynomial Classical
noncomputable section

theorem finite_class_wild_radius {a h d : ℕ} (dp : 0<d) {q : LocalPolynomial}
    (hq : q∈normalizedFactors ((finiteModel (4*a+2) (2^h*d)).map embedTwo))
    {g : Binary} (gi : Irreducible g) (gq : g∣blockReduction q)
    (gd : g∣X^d-1) (nontrivial : ¬g∣X-1) {z : Dyadic}
    (hz : z∈(q.map (algebraMap ℚ_[2] Dyadic)).roots) : ‖z^d-1‖^(2^h)=(2:ℝ)⁻¹ := by
  have jp : 0<2^h*d := Nat.mul_pos (by positivity) dp
  have fm := finite_monic (m:=4*a+2) jp
  obtain ⟨qi,_,qd⟩ := (Polynomial.mem_normalizedFactors_iff (fm.map _).ne_zero).mp hq
  obtain ⟨eq,am,ad⟩ := integral_member fm hq
  have src : z∈((integralRepresentative q).map closureMap).roots := by
    rwa [closureMap,←map_map,eq]
  have zp := finite_divisor_bounded jp ad z src
  have test := root_residue_test am (by rwa [eq]) gi gq src zp
  have near : ‖z^d-1‖<1 := by
    have sm := (test (X^d-1)).mpr (by simpa using gd)
    simpa [atRoot] using sm
  have away : ‖z-1‖=1 := by
    apply le_antisymm
    · rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le zp (by simp))
    · by_contra! low
      have gd := (test (X-1)).mp (by simpa [atRoot] using low)
      exact nontrivial (by simpa using gd)
  apply finite_root_radius dp _ (finite_constant_norm a) near away
  have hF := Multiset.mem_of_le (roots.le_of_dvd ((fm.map _).map (algebraMap ℚ_[2] Dyadic)).ne_zero
    (Polynomial.map_dvd (algebraMap ℚ_[2] Dyadic) qd)) hz
  have eqF : (((finiteModel (4*a+2) (2^h*d)).map embedTwo).map (algebraMap ℚ_[2] Dyadic))=
      (jonesSumPolynomial (4*a+2) (2^h*d)).map (Int.castRingHom Dyadic) := by
    rw [finiteModel,map_map,map_map]
    congr 1
  exact isRoot_of_mem_roots (eqF ▸ hF)

#print axioms finite_class_wild_radius
end
end CunninghamChain.JonesFactorCounting
