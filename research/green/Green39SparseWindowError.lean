import Green39DirectionVacancyMoments

/-! # A sparse-window estimate for the Poisson error -/

open Real Green39DirectionVacancyMoments

namespace Green39SparseWindowError

theorem inflation {s t : ℝ} (norm : s+t=1) (sp : 0 ≤ s) (tp : 0 ≤ t) (m H : ℕ)
    (small : (H:ℝ)*s≤1/2) :
    t^(m-H)≤2*t^m ∧ t^(m-H)-t^m ≤ 2*t^m*(H*s) := by
  have tq : t≤1 := by linarith only [norm,sp]
  have decay (n : ℕ) : 1-(n:ℝ)*s≤t^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have prod := mul_le_mul_of_nonneg_right ih tp
      rw [pow_succ]
      push_cast
      have err : 0≤(n:ℝ)*s^2 := by positivity
      rw [show t=1-s by linarith only [norm]] at prod ⊢
      nlinarith only [prod,err]
  have split : t^(m-H)*t^H ≤ t^m := by
    rw [←pow_add];exact pow_le_pow_of_le_one tp tq (by omega)
  have et : 0≤t^(m-H) := pow_nonneg tp _
  have eq := mul_le_mul_of_nonneg_left (decay H) et
  have floor := mul_le_mul_of_nonneg_left (show (1:ℝ)/2≤1-H*s by linarith only [small]) et
  have bound : t^(m-H)≤2*t^m := by linarith only [split,eq,floor]
  refine ⟨bound,?_⟩
  nlinarith only [split,eq,mul_le_mul_of_nonneg_right bound (show 0≤(H:ℝ)*s by positivity)]

theorem coarse (n m H L : ℕ) {s t : ℝ} (norm : s+t=1) (sp : 0<s) (tp : 0 ≤ t)
    (np : 0<n) (small : (H:ℝ)*s≤1/2) :
    let r := (n:ℝ)*(s*t^m)
    cost n m H L s t ≤ L*r^2*((1+2*L*m)/n+2*L/(n*s)+2*L*(H*s)) := by
  intro r
  obtain ⟨up,diff⟩ := inflation norm sp.le tp m H small
  have npos : 0<(n:ℝ) := by exact_mod_cast np
  have pref : 0≤(L:ℝ)*n*(s*t^m) := by positivity
  dsimp [cost]
  push_cast
  calc
    _ ≤ ((L:ℝ)*n*(s*t^m))*
        (s*t^m+L*n*(s*(2*t^m*(H*s)))+L*(2*t^m)+2*L*m*(s*t^m)) := by
      apply mul_le_mul_of_nonneg_left _ pref
      have a := mul_le_mul_of_nonneg_left diff sp.le
      rw [mul_sub] at a
      have b := mul_le_mul_of_nonneg_left a (show 0≤(L:ℝ)*n by positivity)
      have c := mul_le_mul_of_nonneg_left up (Nat.cast_nonneg L)
      linarith only [b,c]
    _ = _ := by dsimp [r];field_simp;ring

#print axioms inflation
#print axioms coarse

end Green39SparseWindowError
