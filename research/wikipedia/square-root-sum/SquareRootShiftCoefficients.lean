import Mathlib

/-! Half-power derivatives and uniform control of their Taylor coefficients. -/

set_option pp.fullNames true

namespace PolyTime.RadicalShift

open Real Filter
open scoped Topology

noncomputable def falling : ℕ → ℝ
  | 0 => 1
  | n+1 => falling n * (1/2 - (n : ℝ))

noncomputable def coeff (n : ℕ) : ℝ := falling n / (n.factorial : ℝ)

theorem coeff_succ (n : ℕ) : coeff (n+1) = coeff n * ((1/2 - (n : ℝ)) / (n+1)) := by
  simp only [coeff,falling,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ, div_eq_mul_inv, mul_inv_rev]
  ring

theorem coeff_size (n : ℕ) : (1/4 : ℝ)^n ≤ |coeff n| ∧ |coeff n| ≤ 1 := by
  induction n with
  | zero => norm_num [coeff,falling]
  | succ n ih =>
    rw [coeff_succ,abs_mul,pow_succ]
    have h : 1/4 ≤ |(1/2 - (n:ℝ)) / (n+1)| ∧ |(1/2 - (n:ℝ)) / (n+1)| ≤ 1 := by
      cases n with
      | zero => norm_num
      | succ n =>
        rw [abs_div,abs_of_pos (by positivity : 0 < (↑(n+1):ℝ)+1)]
        push_cast
        rw [abs_of_nonpos (by have := Nat.cast_nonneg (α:=ℝ) n; linarith)]
        constructor
        · apply (le_div_iff₀ (by positivity)).mpr
          linarith [Nat.cast_nonneg (α:=ℝ) n]
        · apply (div_le_iff₀ (by positivity)).mpr
          linarith
    exact ⟨mul_le_mul ih.1 h.1 (by norm_num) (abs_nonneg _),
      (mul_le_mul ih.2 h.2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)⟩

theorem half_derivative (n : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv n (fun t : ℝ => t^(1/2:ℝ)) x = falling n * x^(1/2-(n:ℝ)) := by
  induction n generalizing x with
  | zero => simp [falling]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv n (fun t : ℝ => t^(1/2:ℝ)) =ᶠ[𝓝 x]
        (fun t : ℝ => falling n * t^(1/2-(n:ℝ))) :=
      (eventually_gt_nhds hx).mono fun y hy => ih hy
    rw [he.deriv_eq]
    have h := (Real.hasDerivAt_rpow_const (x:=x) (p:=1/2-(n:ℝ)) (Or.inl hx.ne')).const_mul (falling n)
    rw [h.deriv]
    simp only [falling,Nat.cast_succ]
    rw [show (1/2:ℝ)-((n:ℝ)+1)=1/2-(n:ℝ)-1 by ring]
    ring

#print axioms PolyTime.RadicalShift.coeff_size
#print axioms PolyTime.RadicalShift.half_derivative

end PolyTime.RadicalShift
