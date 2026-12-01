import CunninghamJonesRungeErrorDegree
import CunninghamJonesSquareRootTwentysix

/-! Coefficient lists compare the polynomial approximation with its integral quadratic trace. -/
open Polynomial Finset
open CunninghamChain.JonesQuadraticTrace
namespace CunninghamChain.JonesRunge

def digits : ℕ → (ℕ → ℤ) → List ℤ
  | 0,_ => []
  | n+1,f => f 0 :: digits n (fun i => f (i+1))

theorem digits_length (n : ℕ) (f : ℕ → ℤ) : (digits n f).length=n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp [digits,ih]

theorem digits_value {R : Type*} [CommRing R] (z : R) (n : ℕ) (f : ℕ → ℤ) :
    value z (digits n f) = ∑ i ∈ range n, (f i:R)*z^i := by
  induction n generalizing f with
  | zero => simp [digits,value]
  | succ n ih =>
    rw [digits,value,ih,sum_range_succ',Finset.mul_sum]
    simp only [pow_zero,mul_one,pow_succ]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro i _
    ring

noncomputable def coefficients (p : ℤ[X]) := digits (p.natDegree+1) p.coeff

theorem value_coefficients {R : Type*} [CommRing R] (z : R) (p : ℤ[X]) :
    value z (coefficients p)=p.eval₂ (Int.castRingHom R) z := by
  rw [coefficients,digits_value,eval₂_eq_sum_range]
  rfl

theorem constant_truncation (q : ℕ) : (truncation q).coeff 0=oddProduct q := by
  cases q with
  | zero => simp [truncation,oddProduct]
  | succ q =>
    rw [truncation,coeff_add, mul_assoc,coeff_C_mul,coeff_X_mul_zero,mul_zero,add_zero,coeff_C_zero]

theorem truncation_head (q : ℕ) :
    (coefficients (truncation q)).headD 0=oddProduct q := by
  exact constant_truncation q

theorem residual_bound (k : ℕ) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖(residual (k+1)).eval₂ (Int.castRingHom ℂ) z‖ ≤
      (lengthBound (coefficients (residual (k+1))) : ℝ)*‖z‖^k := by
  rw [←value_coefficients]
  apply norm_value _ hz
  rw [coefficients,digits_length]
  have := residual_degree (q:=k+1) (by omega)
  omega

#print axioms residual_bound
end CunninghamChain.JonesRunge
