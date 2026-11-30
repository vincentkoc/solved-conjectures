import Green32GapWindowCells

/-! # Exceptional ratios for intersections of cyclic intervals -/

namespace Green32ShortRatioCatalogue

open Finset Green32ModularShortLines Green32GapWindowCells

noncomputable def short (D : ℕ) := Icc (-(D:ℤ)) (D:ℤ)

noncomputable def ratios (p D : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  ((short D) ×ˢ (short D)).image (fun v => (v.2 : ZMod p)/(v.1 : ZMod p))

theorem count (p D : ℕ) [Fact p.Prime] : (ratios p D).card ≤ (2*D+1)^2 := by
  have h : (short D).card = 2*D+1 := by simp only [short,Int.card_Icc]; omega
  exact (card_image_le).trans_eq (by rw [card_product,h,pow_two])

theorem short_zero {p D : ℕ} {x : ℤ} (small : D<p) (low : |x| ≤ D)
    (vanish : (x : ZMod p)=0) : x=0 := by
  have dvd := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp vanish
  by_contra nz
  have h := Int.le_of_dvd (abs_pos.mpr nz) ((dvd_abs ..).mpr dvd)
  have lt : (D:ℤ) < p := by exact_mod_cast small
  omega

theorem separates {p D : ℕ} [Fact p.Prime] {r t : ZMod p} (small : D<p)
    (outside : r∉ratios p D) {x y : Point} (hx : onLine p r t x) (hy : onLine p r t y)
    (ne : x≠y) : (D:ℤ) < |x.1-y.1| ∨ (D:ℤ) < |x.2-y.2| := by
  by_contra! h
  let a := x.1-y.1
  let b := x.2-y.2
  have ha : a ∈ short D := mem_Icc.mpr (abs_le.mp h.1)
  have hb : b ∈ short D := mem_Icc.mpr (abs_le.mp h.2)
  have line : (b : ZMod p)=r*(a : ZMod p) := by
    unfold onLine at hx hy
    simp only [a,b,Int.cast_sub,hx,hy]
    ring
  have nz : (a : ZMod p)≠0 := by
    intro zero
    have bzero : (b : ZMod p)=0 := by rw [line,zero,mul_zero]
    have ax := short_zero small h.1 zero
    have byy := short_zero small h.2 bzero
    exact ne (Prod.ext (sub_eq_zero.mp ax) (sub_eq_zero.mp byy))
  apply outside
  apply mem_image.mpr
  exact ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,(div_eq_iff nz).mpr line⟩

theorem cell {p s D : ℕ} [Fact p.Prime] {r t : ZMod p} {a b : ℤ} (S : Finset Point)
    (inside : ∀ u ∈ S, box a b s u) (on : ∀ u ∈ S, onLine p r t u)
    (small : 2*s^2 < p) (cut : D<p) (outside : r∉ratios p D) :
    S.card ≤ s/(D+1)+1 :=
  capacity S inside on small (fun _ hx _ hy => separates cut outside (on _ hx) (on _ hy))

end Green32ShortRatioCatalogue

#print axioms Green32ShortRatioCatalogue.count
#print axioms Green32ShortRatioCatalogue.cell
