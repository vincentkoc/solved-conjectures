import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-! # Angular sector for two simultaneous sign constraints -/

open scoped Pointwise

namespace Green53DirectionalPairs
open Set Real

def wedge (a:ℝ) := {z : ℝ×ℝ | |z.2| *sin a < z.1*cos a}

theorem wedge_open (a:ℝ) : IsOpen (wedge a) :=
  isOpen_lt (continuous_snd.abs.mul_const _) (continuous_fst.mul_const _)

theorem polar_wedge {r t a:ℝ} (rp:0<r) (range:|t|≤π) (lo:0≤a) (hi:a≤π/2) :
    (r*cos t,r*sin t)∈wedge a ↔ |t|<π/2-a := by
  change |r*sin t| *sin a<r*cos t*cos a ↔ _
  rw [abs_mul,abs_of_pos rp,mul_assoc,mul_assoc,mul_lt_mul_iff_right₀ rp,
    abs_sin_eq_sin_abs_of_abs_le_pi range,←cos_abs t]
  have id : (sin |t| *sin a<cos |t| *cos a) ↔ 0<cos (|t| +a) := by rw [cos_add]; constructor <;> intro h <;> linarith
  rw [id]
  constructor
  · intro h
    by_contra! larger
    exact (not_lt_of_ge (cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith))) h
  · intro h
    apply cos_pos_of_mem_Ioo
    constructor <;> linarith [abs_nonneg t,pi_pos]

theorem unit_coefficients {u:ℝ} (lo:0≤u) (hi:u≤1) :
    0≤arcsin (sqrt u) ∧ arcsin (sqrt u)≤π/2 ∧
      cos (arcsin (sqrt u))=sqrt (1-u) ∧ sin (arcsin (sqrt u))=sqrt u := by
  have bd : sqrt u≤1 := (sqrt_le_one).mpr hi
  exact ⟨arcsin_nonneg.mpr (sqrt_nonneg _),arcsin_le_pi_div_two _,
    by rw [cos_arcsin,sq_sqrt lo],sin_arcsin (by linarith [sqrt_nonneg u]) bd⟩
end Green53DirectionalPairs

#print axioms Green53DirectionalPairs.wedge
#print axioms Green53DirectionalPairs.wedge_open
#print axioms Green53DirectionalPairs.polar_wedge
#print axioms Green53DirectionalPairs.unit_coefficients
