import Green5NormalTraceFamilies
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-! # Classification by the quadratic character of minus one -/

open scoped MatrixGroups
open Green5RegularTraceClasses Green5UnipotentOrbits Green5UnipotentExclusions
open Green5NegativeOrbitProduct Green5NormalTraceFamilies

namespace Green5InvariantProductFreeClassification

variable {p : ℕ} [Fact p.Prime]

abbrev Eligible (S : Set SL(2, ZMod p)) := IsProductFree S ∧ Invariant S

theorem square_case (hp : 7 ≤ p) (hm : p%4 ≠ 3) {S : Set SL(2, ZMod p)} (hs : Eligible S) :
    S ⊆ {minusId (ZMod p)} := by
  intro g hg
  obtain h|⟨t, ht, hc⟩ := negative_trace hp S hs.2 hs.1 hg
  · exact h
  obtain ⟨z, hz⟩ := (ZMod.exists_sq_eq_neg_one_iff.mpr hm)
  have hzn : z ≠ 0 := by rintro rfl; simp at hz
  have hscl := scaled (-1) t z (by ring) hzn
  have he : t * z ^ 2 = -t := by linear_combination -t * hz
  rw [he] at hscl
  have hb := hs.2 hc.symm hg
  exact (opposite_forbidden (Green5FiniteQuadraticValues.two_ne (p := p) (by omega)) S hs.2 hs.1 ht hb
    (hs.2 hscl hb)).elim

theorem square_alternative (hp : p%4 = 3) (t : ZMod p) (ht : t ≠ 0) :
    IsSquare t ∨ IsSquare (-t) := by
  by_cases h : IsSquare t
  · exact Or.inl h
  have hn : ¬IsSquare (-1:ZMod p) := fun a ↦ (ZMod.exists_sq_eq_neg_one_iff.mp a) hp
  right
  apply (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr ht)).mp
  rw [← neg_one_mul, map_mul, quadraticChar_neg_one_iff_not_isSquare.mpr hn,
    quadraticChar_neg_one_iff_not_isSquare.mpr h]
  norm_num

theorem signed_base (hp : p%4 = 3) (t : ZMod p) (ht : t ≠ 0) :
    IsConj (base (-1) 1 (by ring)) (base (-1) t (by ring)) ∨
    IsConj (base (-1) (-1) (by ring)) (base (-1) t (by ring)) := by
  rcases square_alternative hp t ht with ⟨z, h⟩|⟨z, h⟩
  · have hz : z ≠ 0 := by rintro rfl; simp_all
    have e : (1:ZMod p) * z ^ 2 = t := by linear_combination -h
    exact Or.inl (e ▸ scaled (-1) 1 z (by ring) hz)
  · have hz : z ≠ 0 := by rintro rfl; simp_all
    have e : (-1:ZMod p) * z ^ 2 = t := by linear_combination h
    exact Or.inr (e ▸ scaled (-1) (-1) z (by ring) hz)

theorem nonsquare_case (hp : 7 ≤ p) (hm : p%4 = 3) {S : Set SL(2, ZMod p)} (hs : Eligible S) :
    S ⊆ family (1:ZMod p) ∨ S ⊆ family (-1:ZMod p) := by
  have split {g} (h : g ∈ S) : g = minusId (ZMod p) ∨
      IsConj (base (-1) 1 (by ring)) g ∨ IsConj (base (-1) (-1) (by ring)) g := by
    rcases negative_trace hp S hs.2 hs.1 h with e|⟨t, ht, hc⟩
    · exact Or.inl e
    exact Or.inr ((signed_base hm t ht).imp (fun h' ↦ h'.trans hc) (fun h' ↦ h'.trans hc))
  by_cases h : base (-1:ZMod p) 1 (by ring) ∈ S
  · left
    intro g hg
    apply (mem_family _ _).2
    rcases split hg with e|a|b
    · exact Or.inl e
    · exact Or.inr a
    · exact (opposite_forbidden (Green5FiniteQuadraticValues.two_ne (p := p) (by omega))
        S hs.2 hs.1 one_ne_zero h (hs.2 b.symm hg)).elim
  · right
    intro g hg
    apply (mem_family _ _).2
    rcases split hg with e|a|b
    · exact Or.inl e
    · exact (h (hs.2 a.symm hg)).elim
    · exact Or.inr b

theorem eligible_family (hp : 7 ≤ p) (hm : p%4 = 3) {t : ZMod p} (ht : t ≠ 0) :
    Eligible (p := p) (family t) :=
  ⟨Green5NegativeOrbitProduct.product_free (K := ZMod p) (Green5FiniteQuadraticValues.two_ne (p := p) (by omega))
    (fun h ↦ (ZMod.exists_sq_eq_neg_one_iff.mp h) hm) t ht, invariant_family t⟩

theorem different (hp : 7 ≤ p) (hm : p%4 = 3) : family (1:ZMod p) ≠ family (-1:ZMod p) := by
  intro h
  have h₁ : base (-1:ZMod p) 1 (by ring) ∈ family 1 := (mem_family ..).2 (Or.inr (.refl _))
  have h₂ : base (-1:ZMod p) (-1) (by ring) ∈ family 1 := h ▸ (mem_family ..).2 (Or.inr (.refl _))
  have he := eligible_family hp hm (one_ne_zero : (1:ZMod p) ≠ 0)
  exact opposite_forbidden (Green5FiniteQuadraticValues.two_ne (p := p) (by omega))
    _ he.2 he.1 one_ne_zero h₁ h₂

end Green5InvariantProductFreeClassification
