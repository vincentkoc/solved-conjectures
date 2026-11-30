import Green39UnrestrictedCoverBound
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-! # Doubling of arbitrary small translate witnesses -/

open Finset Green39UnrestrictedCoverBound
open scoped Pointwise Classical

namespace Green39UnrestrictedDoubling

variable {G : Type*} [Fintype G] [AddCommGroup G]

omit [Fintype G] in
theorem cubic (T : Finset G) :
    ((T+T)-T).card*T.card^2 ≤ (T+T).card^3 := by
  classical
  by_cases empty : T=∅
  · simp [empty]
  have pos : 0 < T.card := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
  have bound := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add (nonempty_iff_ne_empty.mpr empty) T 2 1
  simp only [two_nsmul,one_nsmul] at bound
  have nz : (T.card:ℚ≥0) ≠ 0 := by exact_mod_cast pos.ne'
  norm_num only at bound
  field_simp [nz] at bound
  exact_mod_cast bound

theorem doubling_for_cover {k : ℕ} {β C : ℝ} (A T : Finset G) (cover : A+T=univ)
    (avoid : ¬smallTripleCover ⌊β*k*Real.log k⌋₊ A) (cap : (T.card:ℝ) ≤ C*k) :
    β*(k:ℝ)*Real.log k < ((T+T).card/(T.card:ℝ))^3*(C*k) := by
  have nt : T.Nonempty := by
    by_contra! no
    subst T
    have hz := mem_univ (0:G)
    rw [←cover] at hz
    simp at hz
  have tp : 0 < (T.card:ℝ) := by exact_mod_cast card_pos.mpr nt
  have big : ⌊β*k*Real.log k⌋₊ < ((T+T)-T).card := by
    by_contra! h
    exact avoid ⟨T,cover,h⟩
  have bigger := (Nat.lt_of_floor_lt big)
  have cert : (((T+T)-T).card:ℝ)*(T.card:ℝ)^2 ≤ ((T+T).card:ℝ)^3 := by exact_mod_cast cubic T
  have part : (((T+T)-T).card:ℝ) ≤ ((T+T).card/(T.card:ℝ))^3*T.card := by
    rw [div_pow,div_mul_eq_mul_div]
    apply (le_div_iff₀ (pow_pos tp _)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right cert tp.le]
  exact bigger.trans_le (part.trans (mul_le_mul_of_nonneg_left cap (by positivity)))

#print axioms cubic
#print axioms doubling_for_cover

end Green39UnrestrictedDoubling
