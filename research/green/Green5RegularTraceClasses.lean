import Green5FiniteQuadraticValues
import FormalConjectures.GreensOpenProblems.«5»

/-! # Regular trace classes in the special linear group of degree two -/

open scoped MatrixGroups
open Matrix

namespace Green5RegularTraceClasses

variable {p : ℕ} [Fact p.Prime]

def entry {K : Type*} [CommRing K] (a b c d : K) (h : a * d-b * c = 1) : SL(2, K) :=
  ⟨!![a, b;c, d], by simpa [det_fin_two_of] using h⟩

def tr {K : Type*} [CommRing K] (g : SL(2, K)) : K := g 0 0 + g 1 1

theorem tr_entry {K : Type*} [CommRing K] (a b c d : K) (h : a * d-b * c = 1) :
    tr (entry a b c d h) = a+d := rfl

def companion {K : Type*} [CommRing K] (t : K) : SL(2, K) :=
  entry 0 (-1) 1 t (by ring)

theorem conj_companion (hp : 2 < p) (g : SL(2, ZMod p)) (hd : (tr g) ^ 2 ≠ 4) :
    IsConj (companion (tr g)) g := by
  induction g using SpecialLinearGroup.fin_two_induction with
  | h a b c d hdet =>
    change (a+d) ^ 2 ≠ 4 at hd
    have hdisc : (d-a) ^ 2-4 * c*(-b) ≠ 0 := by
      intro h
      apply hd
      linear_combination h + 4 * hdet
    obtain ⟨x, y, hw⟩ := Green5FiniteQuadraticValues.represents hp c (d-a) (-b) 1 hdisc
    let P := entry x (a * x+b * y) y (c * x+d * y) (by linear_combination hw)
    refine isConj_iff.mpr ⟨P, ?_⟩
    apply (mul_inv_eq_iff_eq_mul).2
    apply Subtype.ext
    change !![x, a * x+b * y;y, c * x+d * y] * !![0, -1;1, a+d] =
      !![a, b;c, d] * !![x, a * x+b * y;y, c * x+d * y]
    rw [mul_fin_two, mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;>
      first | linear_combination x * hdet | linear_combination y * hdet

theorem isConj_of_trace (hp : 2 < p) (g h : SL(2, ZMod p))
    (he : tr g = tr h) (hd : (tr g) ^ 2 ≠ 4) : IsConj g h := by
  exact (conj_companion hp g hd).symm.trans (he ▸ conj_companion hp h (he ▸ hd))

def Invariant {G : Type*} [Group G] (S : Set G) : Prop :=
  ∀ ⦃g h⦄, IsConj g h → g ∈ S → h ∈ S

theorem no_regular (hp : 2 < p) (S : Set SL(2, ZMod p)) (hs : Invariant S)
    (hf : IsProductFree S) (g : SL(2, ZMod p)) (hg : g ∈ S) : (tr g) ^ 2 = 4 := by
  by_contra hd
  let t := tr g
  obtain ⟨a, b, c, hab, hh⟩ := Green5FiniteQuadraticValues.companion_entries hp t hd
  let h := entry a b c (t-a) hab
  have h₁ : tr h = t := by change a+(t-a) = t; ring
  have h₂ : tr (companion t * h) = t := by
    change ( (!![0, -1;1, t] * !![a, b;c, t-a]) 0 0 + (!![0, -1;1, t] * !![a, b;c, t-a]) 1 1) = t
    simpa [mul_fin_two, add_assoc] using hh
  have hc : companion t ∈ S := hs (conj_companion hp g hd).symm hg
  have hh' : h ∈ S := hs (isConj_of_trace hp g h h₁.symm hd) hg
  exact (isProductFree_iff.mp hf _ hc _ hh') (hs (isConj_of_trace hp g _ h₂.symm hd) hg)

end Green5RegularTraceClasses
