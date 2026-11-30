import CunninghamJonesOddConductor

/-! Saturation descends to every monic divisor of the Jones polynomial, including reducible degrees. -/
namespace CunninghamChain.JonesFactorCounting
open Algebra Polynomial NumberField
open scoped NumberField Polynomial Classical
noncomputable section

theorem divisor_binary_content {a j : ℕ} (jp : 0<j) {F W : ℤ[X]} (fm : F.Monic)
    (div : F∣jonesSumPolynomial (4*a+2) j) (bound : rootBound F W 1) :
    C (2:ℤ)∣W %ₘ F := by
  let P := jonesSumPolynomial (4*a+2) j
  obtain ⟨G,hg⟩ := div
  have gm : G.Monic := fm.of_mul_monic_left (hg ▸ (jonesSumPolynomial_shape _ _).2 jp)
  have boundP : rootBound P (W*G) 1 := by
    intro z hz
    have eqn : atRoot z P=0 := by
      change eval₂ _ _ P=0
      rw [←eval_map]
      exact isRoot_of_mem_roots hz
    change atRoot z (jonesSumPolynomial (4*a+2) j)=0 at eqn
    rw [hg,map_mul] at eqn
    rw [map_mul,norm_mul]
    rcases mul_eq_zero.mp eqn with ff|gg
    · have small : ‖z‖≤1 := finite_root_norm_le jp (m:=4*a+2) (isRoot_of_mem_roots (by rwa [finite_map_int]))
      apply (mul_le_of_le_one_right (norm_nonneg _) (integral_eval small G)).trans
      apply bound
      apply (mem_roots (fm.map _).ne_zero).mpr
      change eval z (F.map _)=0
      rwa [eval_map]
    · rw [gg,_root_.norm_zero,mul_zero]; unfold radius; positivity
  have dv := binary_divides_of_root_bound jp boundP
  change (jonesSumPolynomial (4*a+2) j).map (Int.castRingHom (ZMod 2))∣(W*G).map (Int.castRingHom (ZMod 2)) at dv
  rw [hg,Polynomial.map_mul,Polynomial.map_mul,mul_dvd_mul_iff_right (gm.map _).ne_zero] at dv
  have zero : (W %ₘ F).map (Int.castRingHom (ZMod 2))=0 := by
    rw [map_modByMonic _ fm]; exact (modByMonic_eq_zero_iff_dvd (fm.map _)).mpr dv
  apply (C_dvd_iff_dvd_coeff ..).mpr
  intro i
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  simpa only [coeff_map,coeff_zero,Int.coe_castRingHom] using congrArg (fun H : Binary => H.coeff i) zero

theorem divisor_exponent_odd {K : Type*} [Field K] [NumberField K]
    (pb : PowerBasis ℚ K) (θ : 𝓞 K) (gen : pb.gen=(θ:K)) {a j : ℕ} (jp : 0<j)
    (div : minpoly ℤ θ∣jonesSumPolynomial (4*a+2) j) : ¬2∣RingOfIntegers.exponent θ := by
  let F := minpoly ℤ θ
  have mp : minpoly ℚ pb.gen=F.map (Int.castRingHom ℚ) := by
    rw [gen]; exact minpoly.isIntegrallyClosed_eq_field_fractions ℚ K θ.isIntegral
  apply exponent_odd_of_two_saturation (primitive_conductor_contains_integer pb θ gen)
  intro x hx
  rw [adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨W,hw⟩ := hx
  change aeval θ W=2*x at hw
  have we : aeval pb.gen W=2*(x:K) := by
    rw [gen]
    change aeval (algebraMap (𝓞 K) K θ) W=_
    rw [aeval_algebraMap_apply,hw,map_mul,map_ofNat]
  have bound : rootBound F W 1 := by
    apply integer_multiple_root_bound pb mp (x:=(x:K)) x.property
    rw [pow_one]; exact we
  obtain ⟨V,hv⟩ := divisor_binary_content jp (minpoly.monic θ.isIntegral) div bound
  have eqn := aeval_modByMonic_eq_self_of_root (p:=W) (minpoly.aeval ℤ θ)
  rw [hv,map_mul,aeval_C,map_ofNat,hw] at eqn
  have out : aeval θ V=x := mul_left_cancel₀ (by norm_num : (2:𝓞 K)≠0) eqn
  rw [←out]
  exact aeval_mem_adjoin_singleton _ _

#print axioms divisor_binary_content
#print axioms divisor_exponent_odd
end
end CunninghamChain.JonesFactorCounting
