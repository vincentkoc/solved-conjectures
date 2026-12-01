import FormalConjectures.Wikipedia.MoserWorm
import Mathlib.Tactic

/-! Integer grid codes for anchored unit-speed worms. -/

set_option pp.fullNames true

namespace MoserWorm.FiniteTests

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Time := Set.Icc (0 : ℝ) 1

structure Trace where
  path : Time → Plane
  lip : LipschitzWith 1 path
  origin : path 0 = 0

noncomputable def sample (m : ℕ) (k : Fin (m+1)) : Time :=
  ⟨(k.val : ℝ) / m, by
    constructor
    · positivity
    · rcases m.eq_zero_or_pos with rfl | hm
      · simp
      · apply (div_le_one (by exact_mod_cast hm : (0 : ℝ) < m)).2
        exact_mod_cast (show k.val ≤ m by omega)⟩

theorem sample_step (m : ℕ) (k : Fin m) :
    dist (sample m k.succ) (sample m k.castSucc) = 1 / (m : ℝ) := by
  change |((k.val + 1 : ℕ) : ℝ) / m - (k.val : ℝ) / m| = _
  rw [← sub_div]
  simp

noncomputable def cell (m : ℕ) (f : Trace) (k : Fin (m+1)) (i : Fin 2) : ℤ :=
  ⌊(m : ℝ) * f.path (sample m k) i⌋

private theorem floor_step {x y : ℝ} (h : |x-y| ≤ 1) :
    -1 ≤ ⌊x⌋ - ⌊y⌋ ∧ ⌊x⌋ - ⌊y⌋ ≤ 1 := by
  have hh := abs_le.mp h
  have h₁ := Int.floor_le_floor (show x ≤ y+1 by linarith)
  have h₂ := Int.floor_le_floor (show y ≤ x+1 by linarith)
  rw [Int.floor_add_one] at h₁ h₂
  omega

theorem cell_step (m : ℕ) (f : Trace) (k : Fin m) (i : Fin 2) :
    -1 ≤ cell m f k.succ i - cell m f k.castSucc i ∧
      cell m f k.succ i - cell m f k.castSucc i ≤ 1 := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (Nat.zero_lt_of_lt k.isLt)
  have h := (PiLp.dist_apply_le (f.path (sample m k.succ))
    (f.path (sample m k.castSucc)) i).trans (f.lip.dist_le_mul _ _)
  rw [sample_step, NNReal.coe_one, one_mul, Real.dist_eq] at h
  apply floor_step
  rw [← mul_sub, abs_mul, abs_of_pos hm]
  calc
    _ ≤ (m : ℝ) * (1 / m) := mul_le_mul_of_nonneg_left h hm.le
    _ = 1 := by field_simp

def trit (a : ℤ) : Fin 3 := if a < 0 then 0 else if a = 0 then 1 else 2

private theorem trit_inj {a b : ℤ} (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1)
    (h : trit a = trit b) : a = b := by
  obtain ⟨_, _⟩ := ha
  obtain ⟨_, _⟩ := hb
  have hv := congrArg Fin.val h
  interval_cases a <;> interval_cases b <;> norm_num [trit] at *

noncomputable def code (m : ℕ) (f : Trace) : Fin m → Fin 2 → Fin 3 :=
  fun k i => trit (cell m f k.succ i - cell m f k.castSucc i)

theorem cell_eq_of_code (m : ℕ) {f g : Trace} (hc : code m f = code m g)
    (k : Fin (m+1)) (i : Fin 2) : cell m f k i = cell m g k i := by
  induction k using Fin.induction with
  | zero =>
    have ht : sample m 0 = 0 := by apply Subtype.ext; simp [sample]
    simp [cell, ht, f.origin, g.origin]
  | succ k ih =>
    have hd := trit_inj (cell_step m f k i) (cell_step m g k i)
      (congrFun (congrFun hc k) i)
    omega

#print axioms cell_step
#print axioms cell_eq_of_code

end MoserWorm.FiniteTests
