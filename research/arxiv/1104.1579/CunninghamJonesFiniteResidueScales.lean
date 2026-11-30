import CunninghamJonesSimpleResidualRadii
import CunninghamJonesFiniteWildClass
import CunninghamJonesLinearClassNorms
import CunninghamJonesFiniteDyadicDegrees

/-! Detecting the full binary power at a root of a finite dyadic Jones factor. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial UniqueFactorizationMonoid
open scoped Polynomial Classical
noncomputable section

theorem nonlinear_residue_scale {a h d : ℕ} (odd : Odd d) (more : 1<2^h) {q : LocalPolynomial}
    (hq : q∈normalizedFactors ((finiteModel (4*a+2) (2^h*d)).map embedTwo))
    {g : Binary} (gi : Irreducible g) (gq : g∣blockReduction q)
    (gd : g∣X^d-1) (nontrivial : ¬g∣X-1) {z : Dyadic}
    (hz : z∈(q.map (algebraMap ℚ_[2] Dyadic)).roots) (zp : ‖z‖≤1)
    (detect : ∀ W : ℤ[X], ‖atRoot z W‖<1 ↔ g∣W.map (reduction 1)) :
    ‖atRoot z (residueLift g)‖^(2^h)=(2:ℝ)⁻¹ := by
  obtain ⟨V,eq⟩ := gd
  have sf : Squarefree (X^d-1:Binary) :=
    (X_pow_sub_one_separable_iff.mpr (ZMod.natCast_ne_zero_iff_odd.mpr odd)).squarefree
  have cop : ¬g∣V := by
    intro div
    exact gi.not_isUnit (sf g (eq ▸ mul_dvd_mul (dvd_refl g) div))
  have value := finite_class_wild_radius odd.pos hq gi gq (show g∣X^d-1 from ⟨V,eq⟩) nontrivial hz
  apply simple_residual_lift_radius (A:=X^d-1) zp more detect (V:=V) _ cop
  · simpa [atRoot] using value
  · simpa using eq

theorem fourfold_specialization (a b : ℕ) :
    ‖(finiteModel (4*a+2) (4*b)).eval 1‖=(2:ℝ)⁻¹ := by
  rw [finite_eval_one,←norm_closureMap]
  have image : closureMap (((4*a+2:ℕ):ℤ_[2])+(4*b:ℕ))=((4*(a+b)+2:ℕ):Dyadic) := by
    rw [map_add,map_natCast,map_natCast]
    push_cast
    ring
  rw [image,finite_constant_norm]
  simpa using (int_norm 2).trans (Padic.norm_p (p:=2))

#print axioms nonlinear_residue_scale
#print axioms fourfold_specialization
end
end CunninghamChain.JonesFactorCounting
