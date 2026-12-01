import Green5RegularTraceClasses

/-! # Vector parameters for central and unipotent elements of the double trace classes -/

open scoped MatrixGroups
open Matrix Green5RegularTraceClasses

namespace Green5UnipotentOrbits

variable {K : Type*} [Field K]

def point (e t : K) (he : e ^ 2 = 1) (x y : K) : SL(2, K) :=
  entry (e-t * x*y) (t * x ^ 2) (-t * y ^ 2) (e+t * x*y) (by linear_combination he)

def base (e t : K) (he : e ^ 2 = 1) := point e t he 1 0

def centerPoint (e : K) (he : e ^ 2 = 1) := point e 0 he 1 0

theorem trace_point (e t : K) (he : e ^ 2 = 1) (x y : K) :
    tr (point e t he x y) = 2 * e := by
  change (e-t * x*y)+(e+t * x*y) = 2 * e
  ring

theorem move_base (e t : K) (he : e ^ 2 = 1) (g : SL(2, K)) :
    g * base e t he = point e t he (g 0 0) (g 1 0) * g := by
  induction g using SpecialLinearGroup.fin_two_induction with
  | h a b c d hdet =>
    apply Subtype.ext
    change !![a, b;c, d] * !![e-t * 1*0, t * 1 ^ 2;-t * 0 ^ 2, e+t * 1*0] =
      !![e-t * a*c, t * a ^ 2;-t * c ^ 2, e+t * a*c] * !![a, b;c, d]
    rw [mul_fin_two, mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;>
      first | linear_combination -t * a*hdet | linear_combination -t * c*hdet | ring

theorem first_column (x y : K) (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ g : SL(2, K), g 0 0 = x ∧ g 1 0 = y := by
  rcases h with hx | hy
  · exact ⟨entry x 0 y x⁻¹ (by simp [hx]), rfl, rfl⟩
  · exact ⟨entry x (-y⁻¹) y 0 (by simp [hy]), rfl, rfl⟩

theorem first_nonzero (g : SL(2, K)) : g 0 0 ≠ 0 ∨ g 1 0 ≠ 0 := by
  have h := g.property
  rw [det_fin_two] at h
  by_contra! hz
  change g.1 0 0 = 0 ∧ g.1 1 0 = 0 at hz
  simp [hz.1, hz.2] at h

theorem conj_base_iff (e t : K) (he : e ^ 2 = 1) (h : SL(2, K)) :
    IsConj (base e t he) h ↔
      ∃ x y : K, (x ≠ 0 ∨ y ≠ 0) ∧ h = point e t he x y := by
  constructor
  · rintro hh
    obtain ⟨g, rfl⟩ := isConj_iff.mp hh
    exact ⟨_, _, first_nonzero g, (mul_inv_eq_iff_eq_mul).2 (move_base e t he g)⟩
  · rintro ⟨x, y, hxy, rfl⟩
    obtain ⟨g, rfl, rfl⟩ := first_column x y hxy
    exact isConj_iff.mpr ⟨g, (mul_inv_eq_iff_eq_mul).2 (move_base e t he g)⟩

theorem trace_fibre (e : K) (he : e ^ 2 = 1) (g : SL(2, K)) (hg : tr g = 2 * e) :
    g = centerPoint e he ∨ ∃ t : K, t ≠ 0 ∧ IsConj (base e t he) g := by
  induction g using SpecialLinearGroup.fin_two_induction with
  | h a b c d hdet =>
    change a+d = 2 * e at hg
    have hq : (a-e) ^ 2 = -b * c := by linear_combination a * hg - hdet + he
    by_cases hb : b = 0
    · subst b
      have ha : a = e := by
        have : (a-e) ^ 2 = 0 := by simpa using hq
        simpa using (sub_eq_zero.mp ((sq_eq_zero_iff).mp this))
      subst a
      have hd : d = e := by linear_combination hg
      subst d
      by_cases hc : c = 0
      · subst c
        left
        apply Subtype.ext
        simp [centerPoint, point, entry]
      · right
        refine ⟨-c, neg_ne_zero.mpr hc, (conj_base_iff ..).2 ⟨0, 1, Or.inr one_ne_zero, ?_⟩⟩
        apply Subtype.ext
        simp [point, entry]
    · right
      refine ⟨b, hb, (conj_base_iff ..).2 ⟨1, (e-a)/b, Or.inl one_ne_zero, ?_⟩⟩
      apply Subtype.ext
      change !![a, b;c, d] = !![e-b * 1*((e-a)/b), b * 1 ^ 2;-b * ((e-a)/b) ^ 2, e+b * 1*((e-a)/b)]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> field_simp [hb] <;>
        first | linear_combination hq | linear_combination hg | ring

end Green5UnipotentOrbits
