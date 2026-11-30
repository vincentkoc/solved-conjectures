import CunninghamJonesRootContentDescent
import CunninghamJonesDyadicSpecialization

/-! An arbitrary integer polynomial is detected through its monic remainder at all Jones roots. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial
open scoped Polynomial Classical
noncomputable section

theorem evaluate_remainder {P : ℤ[X]} (W : ℤ[X]) {z : Dyadic}
    (hz : z∈(P.map (Int.castRingHom Dyadic)).roots) : atRoot z (W %ₘ P)=atRoot z W := by
  have van : atRoot z P=0 := by
    change eval₂ (Int.castRingHom Dyadic) z P=0
    rw [←eval_map]
    exact isRoot_of_mem_roots hz
  have eq := congrArg (atRoot z) (modByMonic_add_div W P)
  simpa only [map_add,map_mul,van,zero_mul,add_zero] using eq

theorem root_bound_remainder (P W : ℤ[X]) (s : ℕ) : rootBound P W s ↔ rootBound P (W %ₘ P) s := by
  constructor <;> intro h z hz
  · rw [evaluate_remainder W hz]; exact h z hz
  · rw [←evaluate_remainder W hz]; exact h z hz

theorem finite_root_content (a : ℕ) {j : ℕ} (jp : 0<j) (W : ℤ[X]) (s : ℕ) :
    rootBound (jonesSumPolynomial (4*a+2) j) W s ↔
      C ((2:ℤ)^s)∣W %ₘ jonesSumPolynomial (4*a+2) j := by
  rw [root_bound_remainder]
  exact ⟨content_of_reduced_root_bound jp s (degree_modByMonic_lt _ ((jonesSumPolynomial_shape _ _).2 jp)),
    root_bound_of_scalar jp⟩

theorem jones_root_content {t j : ℕ} (odd : Odd t) (jp : 0<j) (W : ℤ[X]) (s : ℕ) :
    rootBound (jonesSumPolynomial (jonesConstant t) j) W s ↔
      ∀ i,(2:ℤ)^s∣(W %ₘ jonesSumPolynomial (jonesConstant t) j).coeff i := by
  obtain ⟨a,ha⟩ := jones_constant_two_mod_four odd
  rw [ha,finite_root_content a jp W s,C_dvd_iff_dvd_coeff]

#print axioms finite_root_content
#print axioms jones_root_content
end
end CunninghamChain.JonesFactorCounting
