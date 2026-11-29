import Green35WindowValue
import Mathlib.Algebra.Polynomial.Degree.Support

/-! Turning a window-feasible probability vector into a nonnegative polynomial with small square coefficients. -/
namespace Green35Polynomial
open Finset Polynomial Green35Window

/-- The generating polynomial of the bin masses. -/
noncomputable def profilePoly {n : ℕ} (p : Fin n → ℝ) : ℝ[X] :=
  ∑ i, monomial i.val (p i)

/-- The polynomial of an unnormalized uniform interval of length `h`. -/
noncomputable def intervalPoly (h : ℕ) : ℝ[X] := ∑ a ∈ range h, X^a

theorem interval_coeff (h k : ℕ) : (intervalPoly h).coeff k = if k<h then 1 else 0 := by
  classical
  simp [intervalPoly,finsetSum_coeff,coeff_X_pow]

private theorem profile_sq {n : ℕ} (p : Fin n → ℝ) :
    (profilePoly p)^2 = ∑ i, ∑ j, monomial (i.val+j.val) (p i*p j) := by
  simp [profilePoly,pow_two,sum_mul_sum,monomial_mul_monomial]

private theorem monomial_interval_coeff (v : ℝ) (a h k : ℕ) :
    (monomial a v * intervalPoly h).coeff k = if a≤k ∧ k<a+h then v else 0 := by
  rw [← C_mul_X_pow_eq_monomial,mul_assoc,coeff_C_mul,coeff_X_pow_mul']
  by_cases ha : a≤k
  · rw [if_pos ha,interval_coeff]
    by_cases hb : k<a+h
    · rw [if_pos (by omega),if_pos ⟨ha,hb⟩,mul_one]
    · rw [if_neg (by omega),if_neg (by simp [hb]),mul_zero]
  · rw [if_neg ha,if_neg (by simp [ha]),mul_zero]

/-- Multiplication of the square by a uniform interval reads one exact window of ordered mass. -/
theorem window_coeff {n : ℕ} (p : Fin n → ℝ) (h k : ℕ) :
    ((profilePoly p)^2 * intervalPoly h).coeff k = windowMass p ((k:ℤ)-h) h := by
  rw [profile_sq]
  simp only [sum_mul,finsetSum_coeff,monomial_interval_coeff,windowMass]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  congr 1
  apply propext
  omega

/-- Normalizing after smoothing gives a polynomial of value one at one. -/
noncomputable def smooth {n : ℕ} (p : Fin n → ℝ) (h : ℕ) : ℝ[X] :=
  C ((h:ℝ)⁻¹) * (profilePoly p * intervalPoly h)

theorem eval_smooth {n h : ℕ} {p : Fin n → ℝ} (hp : IsProfile p) (hh : 0 < h) :
    (smooth p h).eval 1 = 1 := by
  simp [smooth,profilePoly,intervalPoly,eval_finsetSum,hp.2, Nat.ne_of_gt hh]

theorem smooth_nonneg {n h : ℕ} {p : Fin n → ℝ} (hp : IsProfile p) (k : ℕ) :
    0 ≤ (smooth p h).coeff k := by
  rw [smooth,coeff_C_mul]
  apply mul_nonneg (by positivity)
  simp only [profilePoly,sum_mul,finsetSum_coeff,monomial_interval_coeff]
  apply sum_nonneg
  intro i _
  split <;> first | exact hp.1 i | exact le_rfl

theorem smooth_degree {n h : ℕ} (p : Fin n → ℝ) (hn : 0<n) (hh : 0<h) :
    (smooth p h).natDegree < n+h-1 := by
  have a : (profilePoly p).natDegree ≤ n-1 :=
    natDegree_sum_le_of_forall_le univ _ fun i _ => (natDegree_monomial_le ..).trans (by have := i.isLt;omega)
  have b : (intervalPoly h).natDegree ≤ h-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    rw [natDegree_X_pow]
    have := mem_range.mp hi
    omega
  have c : (profilePoly p*intervalPoly h).natDegree ≤ (profilePoly p).natDegree+(intervalPoly h).natDegree := natDegree_mul_le
  have d : (C ((h:ℝ)⁻¹)*(profilePoly p*intervalPoly h)).natDegree ≤ (C ((h:ℝ)⁻¹)).natDegree+(profilePoly p*intervalPoly h).natDegree := natDegree_mul_le
  rw [natDegree_C,zero_add] at d
  unfold smooth
  omega

/-- Each square coefficient of the normalized polynomial is bounded by a
single-window cap averaged over the last smoothing factor. -/
theorem smooth_square_coeff {n h : ℕ} (hn : 0<n) (hh : 0<h)
    {p : Fin n → ℝ} {M : ℝ} (hM : 0≤M) (cap : WindowCap p M) (k : ℕ) :
    ((smooth p h)^2).coeff k ≤ ((h:ℝ)+1)*M/(n*h) := by
  let P := profilePoly p
  let U := intervalPoly h
  have eq : (smooth p h)^2 = C (((h:ℝ)⁻¹)^2) * ((P^2*U)*U) := by
    rw [C_pow];dsimp [smooth,P,U];ring
  have np : (0:ℝ)<n := by exact_mod_cast hn
  have hp : (0:ℝ)<h := by exact_mod_cast hh
  let B := ((h:ℝ)+1)*M/n
  have bp : 0≤B := by dsimp [B];positivity
  have bound (d : ℕ) : (P^2*U).coeff d ≤ B := by
    rw [window_coeff]
    exact (le_div_iff₀ np).mpr (by simpa [mul_comm (n:ℝ)] using cap ((d:ℤ)-h) h)
  have total : ((P^2*U)*U).coeff k ≤ h*B := by
    change ((P^2*U)*∑ a ∈ range h, X^a).coeff k ≤ _
    simp only [mul_sum,finsetSum_coeff,coeff_mul_X_pow']
    calc
      _ ≤ ∑ _a ∈ range h, B := by
        apply sum_le_sum
        intro a _
        split <;> first | exact bound _ | exact bp
      _ = _ := by simp
  rw [eq,coeff_C_mul]
  apply (mul_le_mul_of_nonneg_left total (sq_nonneg _)).trans_eq
  dsimp [B]
  field_simp

#print axioms profilePoly
#print axioms intervalPoly
#print axioms interval_coeff
#print axioms window_coeff
#print axioms smooth
#print axioms eval_smooth
#print axioms smooth_nonneg
#print axioms smooth_degree
#print axioms smooth_square_coeff
end Green35Polynomial
