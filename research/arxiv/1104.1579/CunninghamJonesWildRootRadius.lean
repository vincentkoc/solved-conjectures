import CunninghamJonesWildBinomialRadius
import CunninghamJonesRootProduct

/-! Exact radii of nontrivial odd-order residue classes for roots of the limiting Jones polynomial. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial
open scoped Polynomial

theorem root_wild_radius {d h : ℕ} (dp : 0<d) {z : Dyadic} (root : z∈(model (2^h*d)).roots)
    (near : ‖z^d-1‖<1) (away : ‖z-1‖=1) : ‖z^d-1‖^(2^h)=(2:ℝ)⁻¹ := by
  have u : ‖z^d‖=1 := by
    have lt : ‖z^d-1‖<‖(1:Dyadic)‖ := by simpa using near
    rw [show z^d=(z^d-1)+1 by ring,IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm lt.ne,
      max_eq_right lt.le,norm_one]
  have unit : ‖z‖=1 := by
    rw [norm_pow] at u
    apply le_antisymm
    · by_contra! gt
      exact (one_lt_pow₀ gt dp.ne').ne' u
    · by_contra! lt
      exact (pow_lt_one₀ (norm_nonneg z) lt dp.ne').ne u
  have zero := model_root root
  change eval₂ (Int.castRingHom Dyadic) z (limitForm (2^h*d))=0 at zero
  simp [limitForm,pow_succ] at zero
  have eq : (3*z)*(z^(2^h*d)-1)= -(2*(z-1)) := by linear_combination zero
  have val := congrArg norm eq
  simp only [norm_mul,norm_neg,norm_three,unit,away,one_mul,mul_one] at val
  have hpow : (z^d)^(2^h)=z^(2^h*d) := by rw [←pow_mul,Nat.mul_comm]
  have two : ‖(2:Dyadic)‖=(2:ℝ)⁻¹ := by
    have v := (int_norm 2).trans (Padic.norm_p (p:=2))
    simpa using v
  exact (wild_binomial_radius (by rw [two];norm_num) near h (hpow ▸ val)).trans two

#print axioms root_wild_radius
end CunninghamChain.JonesFactorCounting
