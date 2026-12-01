import Mathlib

/-! # Elementary two-sided bounds for the volume of a binary Hamming ball -/

open Finset Real

namespace Green49BinomialModeBounds

def volume (n r : ℕ) := ∑ j ∈ range (r+1), n.choose j

noncomputable def term (n j : ℕ) (t : ℝ) := (n.choose j : ℝ)*t^j

theorem partition (n : ℕ) (t : ℝ) : (1+t)^n = ∑ j ∈ range (n+1), term n j t := by
  rw [add_comm, add_pow]
  simp [term, mul_comm]

theorem recurrence (n j : ℕ) (t : ℝ) :
    term n (j+1) t * (j+1:ℕ) = term n j t * ((n-j:ℕ)*t) := by
  have eq : (n.choose (j+1):ℝ)*(j+1:ℕ) = (n.choose j:ℝ)*(n-j:ℕ) := by
    exact_mod_cast Nat.choose_succ_right_eq n j
  unfold term
  rw [pow_succ]
  linear_combination t^j*t*eq

/-- At the tilt `r/(n-r)`, the shell of radius `r` has largest mass. -/
theorem mode {n r : ℕ} (hr : r < n) (j : ℕ) :
    term n j ((r:ℝ)/(n-r:ℕ)) ≤ term n r ((r:ℝ)/(n-r:ℕ)) := by
  let t : ℝ := (r:ℝ)/(n-r:ℕ)
  have pos : (0:ℝ) < (n-r:ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hr
  have nn (k : ℕ) : 0 ≤ term n k t := by unfold term t; positivity
  have up : MonotoneOn (fun k => term n k t) (Set.Iic r) := by
    apply monotoneOn_of_le_succ Set.ordConnected_Iic
    intro k _ _ next
    have step : k+1 ≤ r := next
    have prod : (k+1)*(n-r) ≤ (n-k)*r := by
      rw [Nat.mul_comm (n-k)]
      exact Nat.mul_le_mul step (Nat.sub_le_sub_left (by omega) _)
    have ratio : (k+1:ℕ) ≤ ((n-k:ℕ):ℝ)*t := by
      dsimp [t]
      rw [← mul_div_assoc, le_div_iff₀ pos]
      exact_mod_cast prod
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<(k+1:ℕ))
    change term n k t * (k+1:ℕ) ≤ term n (k+1) t * (k+1:ℕ)
    rw [recurrence]
    exact mul_le_mul_of_nonneg_left ratio (nn _)
  have down : AntitoneOn (fun k => term n k t) (Set.Ici r) := by
    apply antitoneOn_of_succ_le Set.ordConnected_Ici
    intro k _ prev _
    have left : r ≤ k := prev
    have prod : (n-k)*r ≤ (k+1)*(n-r) := by
      rw [Nat.mul_comm (n-k)]
      exact Nat.mul_le_mul (by omega) (Nat.sub_le_sub_left left _)
    have ratio : ((n-k:ℕ):ℝ)*t ≤ (k+1:ℕ) := by
      dsimp [t]
      rw [← mul_div_assoc, div_le_iff₀ pos]
      exact_mod_cast prod
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<(k+1:ℕ))
    change term n (k+1) t * (k+1:ℕ) ≤ term n k t * (k+1:ℕ)
    rw [recurrence]
    exact mul_le_mul_of_nonneg_left ratio (nn _)
  exact (le_total j r).elim (fun h => up h (show r ∈ Set.Iic r from le_refl r) h) (fun h => down (show r ∈ Set.Ici r from le_refl r) h h)

/-- At positive radius below the dimension the mode gives a polynomial-factor lower bound. -/
theorem lower {n r : ℕ} (hr : r < n) :
    (1+(r:ℝ)/(n-r:ℕ))^n ≤ (n+1:ℕ) * ((volume n r:ℝ) * ((r:ℝ)/(n-r:ℕ))^r) := by
  let t := (r:ℝ)/(n-r:ℕ)
  have small : n.choose r ≤ volume n r := single_le_sum (f := fun j => n.choose j)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self r))
  calc
    _ = ∑ j ∈ range (n+1), term n j t := partition _ _
    _ ≤ ∑ _j ∈ range (n+1), term n r t := sum_le_sum (fun j _ => mode hr j)
    _ = (n+1:ℕ)*term n r t := by simp
    _ ≤ _ := by unfold term; gcongr

/-- Tilting at any `0 < t ≤ 1` bounds the entire lower ball. -/
theorem upper (n r : ℕ) (fit : r ≤ n) {t : ℝ} (ht : 0 ≤ t) (cap : t ≤ 1) :
    (volume n r:ℝ)*t^r ≤ (1+t)^n := by
  rw [partition, volume, Nat.cast_sum, sum_mul]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.succ_le_succ fit)) (fun i _ _ => show 0 ≤ term n i t by unfold term; positivity))
  apply sum_le_sum
  intro j hj
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht cap (by simpa using hj))
    (Nat.cast_nonneg _)

end Green49BinomialModeBounds

#print axioms Green49BinomialModeBounds.mode
#print axioms Green49BinomialModeBounds.lower
#print axioms Green49BinomialModeBounds.upper
