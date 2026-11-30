import CunninghamJonesBinaryCoefficientDivisibility

/-! Descent from the binary test to all powers of two in the reduced integer polynomial. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial
open scoped Polynomial Classical
noncomputable section

theorem atRoot_int_constant (z : Dyadic) (c : ℤ) : atRoot z (C c)=(c:Dyadic) := by
  change eval₂ (Int.castRingHom Dyadic) z (C c)=_
  rw [eval₂_C];rfl

theorem norm_two_scalar (z : Dyadic) (s : ℕ) : ‖atRoot z (C ((2:ℤ)^s))‖=radius s := by
  rw [atRoot_int_constant,Int.cast_pow,Int.cast_ofNat,norm_pow]
  have two : ‖(2:Dyadic)‖=(2:ℝ)⁻¹ := by simpa using (int_norm 2).trans (Padic.norm_p (p:=2))
  rw [two];simp [radius]

theorem root_bound_of_scalar {m j s : ℕ} (jp : 0<j) {W : ℤ[X]} (div : C ((2:ℤ)^s)∣W) :
    rootBound (jonesSumPolynomial m j) W s := by
  obtain ⟨V,rfl⟩ := div
  intro z hz
  have small : ‖z‖≤1 := finite_root_norm_le jp (m:=m) (isRoot_of_mem_roots (by
    rwa [finite_map_int]))
  rw [map_mul,norm_mul,norm_two_scalar]
  exact mul_le_of_le_one_right (by unfold radius;positivity) (integral_eval small _)

theorem content_of_reduced_root_bound {a j : ℕ} (jp : 0<j) (s : ℕ) {W : ℤ[X]}
    (deg : W.degree<(jonesSumPolynomial (4*a+2) j).degree)
    (bound : rootBound (jonesSumPolynomial (4*a+2) j) W s) : C ((2:ℤ)^s)∣W := by
  induction s generalizing W with
  | zero => simp
  | succ s ih =>
    have first : rootBound (jonesSumPolynomial (4*a+2) j) W 1 := by
      intro z hz
      change _ ≤ (1/2:ℝ)^1
      exact (bound z hz).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (Nat.le_add_left 1 s))
    obtain ⟨V,eq⟩ := even_coefficients_of_root_bound jp deg first
    have vdeg : V.degree<(jonesSumPolynomial (4*a+2) j).degree := by
      rwa [eq,mul_comm,degree_mul_C (by norm_num)] at deg
    have vbound : rootBound (jonesSumPolynomial (4*a+2) j) V s := by
      intro z hz
      have h := bound z hz
      have two := norm_two_scalar z 1
      simp only [pow_one] at two
      rw [eq,map_mul,norm_mul,two] at h
      dsimp [radius] at h ⊢
      rw [pow_one,pow_succ' _ s] at h
      linarith
    obtain ⟨Q,hQ⟩ := ih vdeg vbound
    refine ⟨Q,?_⟩
    rw [eq,hQ,pow_succ',Polynomial.C_mul,mul_assoc]

#print axioms root_bound_of_scalar
#print axioms content_of_reduced_root_bound
end
end CunninghamChain.JonesFactorCounting
