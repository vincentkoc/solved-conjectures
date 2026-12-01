import CunninghamJonesRungeIntegralValues
import CunninghamJonesQuadraticRootTrace

/-! Bounds on the norm and on the real trace of the square-root polynomial. -/
open Polynomial Finset
open CunninghamChain.JonesQuadraticTrace
namespace CunninghamChain.JonesRunge

theorem ones_size (n : ℕ) : lengthBound (List.replicate n 1)=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,lengthBound,ih,Nat.add_comm]

theorem size_bounds (n : ℕ) {m : ℕ} (hm : 2 ≤ m) {z : ℂ} (radius : 1 ≤ ‖z‖)
    (root : (m:ℂ)+z*value z (List.replicate (n+1) 1)=0)
    (aff : z^(n+1+1)=(m:ℂ)-((m:ℂ)-1)*z) :
    ‖z‖^(n+1) ≤ 2*m ∧ (m:ℝ) ≤ (n+1:ℕ)*‖z‖^(n+1) := by
  constructor
  · have h := norm_sub_le (m:ℂ) (((m:ℂ)-1)*z)
    rw [←aff,norm_pow,norm_mul,Complex.norm_natCast] at h
    have mm : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have nm : ‖(m:ℂ)-1‖=(m:ℝ)-1 := by
      rw [←Complex.ofReal_natCast,←Complex.ofReal_one,←Complex.ofReal_sub,
        Complex.norm_of_nonneg (sub_nonneg.mpr mm)]
    rw [nm,pow_succ] at h
    have hr := mul_le_mul_of_nonneg_left radius (show 0 ≤ (m:ℝ) by positivity)
    have prod : ‖z‖^(n+1)*‖z‖ ≤ (2*m)*‖z‖ := by nlinarith only [h,hr,radius]
    exact le_of_mul_le_mul_right prod (by linarith)
  · have e : (m:ℂ)=-(z*value z (List.replicate (n+1) 1)) := eq_neg_of_add_eq_zero_left root
    have ne:=congrArg norm e
    rw [Complex.norm_natCast,norm_neg,norm_mul] at ne
    have le:=norm_value z radius (List.replicate (n+1) 1) n (by simp)
    rw [ones_size] at le
    rw [ne,pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_left le (norm_nonneg z)]

theorem force_vanishing (k : ℕ) {w E : ℂ} {m r D L : ℝ} {T : ℤ}
    (nonnegative : 0 ≤ m) (scale_pos : 0 < D) (radius : 1 ≤ r)
    (height : r^(2*(k+1)) ≤ 2*m) (error : ‖E‖ ≤ L*r^k)
    (residual_eq : E=w^2+((D^2*m:ℝ):ℂ))
    (exactTrace : (T:ℝ)=2*w.re) (large : 2*L^2 < D^2*r^2) : T=0 := by
  by_contra ne
  have ht : 1 ≤ (T:ℝ)^2 := by
    exact_mod_cast (show (1:ℤ) ≤ T^2 by have pos := sq_pos_of_ne_zero ne; omega)
  have sq := square_error w (D^2*m)
  rw [←residual_eq,←exactTrace] at sq
  have err2 := pow_le_pow_left₀ (norm_nonneg _) error 2
  have dm := le_mul_of_one_le_right (show 0 ≤ D^2*m by positivity) ht
  have bound := dm.trans (sq.trans err2)
  have bad := mul_lt_mul_of_pos_right large (show 0 < (r^k)^2 by positivity)
  rw [show 2*(k+1)=(k*2)+2 by omega,pow_add,pow_mul] at height
  have h := mul_le_mul_of_nonneg_left height (sq_nonneg D)
  nlinarith only [bad,h,bound]

#print axioms force_vanishing
end CunninghamChain.JonesRunge
