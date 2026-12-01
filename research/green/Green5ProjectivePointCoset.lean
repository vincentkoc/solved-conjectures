import Green5RegularTraceClasses

/-! # A product-free coset of a projective point stabilizer -/

open scoped MatrixGroups
open Matrix Green5RegularTraceClasses

namespace Green5ProjectivePointCoset

variable (K : Type*) [Field K]

def transporter : Set SL(2, K) := {g | g 0 0 = 0}

theorem transporter_free : IsProductFree (transporter K) := by
  apply isProductFree_iff.mpr
  intro g hg h hh
  change g 0 0 = 0 at hg
  change h 0 0 = 0 at hh
  have hgd := g.property
  have hhd := h.property
  rw [det_fin_two] at hgd hhd
  have gb : g 0 1 ≠ 0 := by
    intro hb
    change g.1 0 0 = 0 at hg
    change g.1 0 1 = 0 at hb
    simp [hg, hb] at hgd
  have hc : h 1 0 ≠ 0 := by
    intro hc
    change h.1 0 0 = 0 at hh
    change h.1 1 0 = 0 at hc
    simp [hh, hc] at hhd
  change (g.1 * h.1) 0 0 ≠ 0
  change g.1 0 0 = 0 at hg
  simpa [Matrix.mul_apply, Fin.sum_univ_two, hg] using mul_ne_zero gb hc

def coordinates : ({b : K // b ≠ 0} × K) ≃ transporter K where
  toFun v := ⟨entry 0 v.1.1 (-(v.1.1)⁻¹) v.2 (by simp [v.1.2]), rfl⟩
  invFun g := ⟨⟨g.1 0 1, by
    have hd := g.1.property
    have hz := g.property
    change g.1.1 0 0 = 0 at hz
    rw [det_fin_two] at hd
    intro h
    change g.1.1 0 1 = 0 at h
    simp [h, hz] at hd⟩, g.1 1 1⟩
  left_inv _ := rfl
  right_inv g := by
    have hd := g.1.property
    have hz := g.property
    change g.1.1 0 0 = 0 at hz
    rw [det_fin_two, hz, zero_mul, zero_sub] at hd
    have hb : g.1.1 0 1 ≠ 0 := by rintro h; simp [h] at hd
    have hc : -(g.1.1 0 1)⁻¹ = g.1.1 1 0 := by field_simp [hb]; linear_combination hd
    apply Subtype.ext
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> first | exact hz.symm | exact hc | rfl

theorem transporter_card [Fintype K] : (transporter K).ncard = (Fintype.card K-1) * Fintype.card K := by
  classical
  rw [← Set.fintypeCard_eq_ncard]
  rw [← Fintype.card_congr (coordinates K), Fintype.card_prod]
  simp [Fintype.card_subtype_compl]

end Green5ProjectivePointCoset
