import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic

/-! Fourier transitions of a cyclic perturbation of the seven-cycle edge weights. -/

namespace Green38HeptagonEdgeHarmonics

open Finset ComplexConjugate

abbrev Vertex := ZMod 7

noncomputable def wave (k x : Vertex) : ℂ := ZMod.stdAddChar (k*x)

noncomputable def edgeAction (u v : Vertex → ℂ) (x : Vertex) : ℂ :=
  u x * v (x+1) + u (x-1) * v (x-1)

theorem wave_add (k x y : Vertex) : wave k (x+y) = wave k x * wave k y := by
  simp only [wave, mul_add, AddChar.map_add_eq_mul]

theorem add_wave (k l x : Vertex) : wave (k+l) x = wave k x * wave l x := by
  simp only [wave, add_mul, AddChar.map_add_eq_mul]

theorem edge_transition (h k x : Vertex) :
    edgeAction (wave h) (wave k) x = (wave k 1 + wave (h+k) (-1)) * wave (h+k) x := by
  rw [edgeAction, wave_add k x 1, ← add_wave h k (x-1), sub_eq_add_neg, wave_add,
    add_wave h k x]
  ring

theorem null_transition {h k a : Vertex}
    (hh : h ∈ ({3,-3} : Finset Vertex)) (hk : k ∈ ({3,-3} : Finset Vertex))
    (ha : a ∈ ({3,-3} : Finset Vertex)) :
    (∑ x : Vertex, edgeAction (wave h) (wave k) x * wave (-a) x) = 0 := by
  have hne : h+k-a ≠ 0 := by fin_cases hh <;> fin_cases hk <;> fin_cases ha <;> decide
  simp_rw [edge_transition, mul_assoc, ← add_wave]
  rw [← Finset.mul_sum]
  have hor : (∑ x : Vertex, wave (h+k + -a) x) = 0 := by
    simpa [wave, ← sub_eq_add_neg, hne, mul_comm] using
      AddChar.sum_mulShift (h+k-a) (ZMod.isPrimitive_stdAddChar 7)
  rw [hor, mul_zero]

theorem nonzero_row_response (h : Vertex) : wave 0 1 + wave h (-1) ≠ 0 := by
  have hp : wave h (-1)^7 = 1 := by
    rw [wave, ← AddChar.map_nsmul_eq_pow]
    simp [nsmul_eq_mul, show (7:Vertex) = 0 by decide]
  have h0 : wave 0 1 = 1 := by simp [wave]
  rw [h0]
  intro hz
  have he : wave h (-1) = -1 := by linear_combination hz
  rw [he] at hp
  norm_num at hp

end Green38HeptagonEdgeHarmonics
