import JugglerTerminatingCount
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Near-linear counts at explicit cutoffs, using only the even branch down to the seed two. -/

set_option pp.fullNames true

namespace JugglerConjecture.EvenPreimages

def squareSeed (r : ℕ) : ℕ := 2 ^ 2 ^ r

theorem seed_terminates (r : ℕ) : jugglerStep^[r + 1] (squareSeed r) = 1 := by
  induction r with
  | zero =>
    change jugglerStep 2 = 1
    rw [step_of_even (by decide)]
    exact (Nat.eq_sqrt.mpr (by decide)).symm
  | succ r ih =>
    have hsq : squareSeed (r + 1) = squareSeed r ^ 2 := by
      simp only [squareSeed, pow_succ 2 r, pow_mul]
    have he : Even (squareSeed (r + 1)) := by
      exact even_two.pow_of_ne_zero (by positivity)
    rw [Function.iterate_succ_apply, step_of_even he, hsq, Nat.sqrt_eq']
    exact ih

theorem square_cutoff_bound {m : ℕ} (hm : 0 < m) : (m + 1) ^ m ≤ 3 * m ^ m := by
  have mp : (0 : ℝ) < m := by exact_mod_cast hm
  have fac : (m : ℝ) + 1 = (1 + (m : ℝ)⁻¹) * m := by field_simp
  have h := mul_le_mul_of_nonneg_right
    ((Real.one_add_inv_pow_le_exp (n := m)).trans Real.exp_one_lt_three.le)
    (pow_nonneg mp.le m)
  have h' : ((m : ℝ) + 1) ^ m ≤ 3 * (m : ℝ) ^ m := by rwa [fac, mul_pow]
  exact_mod_cast h'

theorem near_linear_count (r : ℕ) :
    let k := 2 ^ r
    let m := squareSeed r
    let X := (m + 1) ^ m
    (X : ℝ) * Real.log (Real.log X) ≤
      6 * Real.log X * (terminating X (k + (r + 1))).card := by
  dsimp only
  let k := 2 ^ r
  let m := squareSeed r
  let X := (m + 1) ^ m
  let C := (terminating X (k + (r + 1))).card
  change (X : ℝ) * Real.log (Real.log X) ≤ 6 * Real.log X * C
  have hm : 0 < m := by dsimp [m, squareSeed]; positivity
  have ha : 2 ^ k = m := rfl
  have hc : m ^ (m - 1) ≤ C := by
    have q := count_from_seed (m := m) (k := k) (X := X) hm
      (by rw [ha]) ⟨r + 1, le_rfl, seed_terminates r⟩
    rwa [ha] at q
  have hcount : X ≤ 3 * m * C := by
    calc
      X ≤ 3 * m ^ m := square_cutoff_bound hm
      _ = 3 * m * m ^ (m - 1) := by
        rw [Nat.mul_assoc, Nat.mul_comm m (m ^ (m - 1)), ← pow_succ, Nat.sub_add_cancel hm]
      _ ≤ 3 * m * C := Nat.mul_le_mul_left _ hc
  have cr : (X : ℝ) ≤ 3 * m * C := by exact_mod_cast hcount
  have mr : (0 : ℝ) < m := by exact_mod_cast hm
  have pos : 0 < Real.log ((m : ℝ) + 1) := Real.log_pos (by linarith)
  have lx : Real.log X = m * Real.log ((m : ℝ) + 1) := by
    simp [X, Real.log_pow]
  have mono := Real.log_le_log mr (show (m : ℝ) ≤ m + 1 by linarith)
  have small := Real.log_le_sub_one_of_pos pos
  have ll : Real.log (Real.log X) ≤ 2 * Real.log ((m : ℝ) + 1) := by
    rw [lx, Real.log_mul mr.ne' pos.ne']
    linarith
  calc
    _ ≤ (X : ℝ) * (2 * Real.log ((m : ℝ) + 1)) := mul_le_mul_of_nonneg_left ll (by positivity)
    _ ≤ (3 * m * C : ℝ) * (2 * Real.log ((m : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right cr (by positivity)
    _ = _ := by rw [lx]; ring

theorem arbitrarily_large_cutoffs (B : ℕ) :
    ∃ X > B, ∃ T : ℕ, (X : ℝ) * Real.log (Real.log X) ≤
      6 * Real.log X * (terminating X T).card := by
  let m := squareSeed B
  have h₁ : B < m := (show B < 2 ^ B from Nat.lt_two_pow_self).trans Nat.lt_two_pow_self
  have hm : m ≠ 0 := by omega
  exact ⟨(m + 1) ^ m, h₁.trans_le ((Nat.le_succ m).trans (Nat.le_self_pow hm _)),
    2 ^ B + (B + 1), near_linear_count B⟩

#print axioms JugglerConjecture.EvenPreimages.arbitrarily_large_cutoffs
#print axioms JugglerConjecture.EvenPreimages.seed_terminates
#print axioms JugglerConjecture.EvenPreimages.square_cutoff_bound
#print axioms JugglerConjecture.EvenPreimages.near_linear_count

end JugglerConjecture.EvenPreimages
