import DescartesSpoofPopulation
import QuasiperfectOddSquare
import FormalConjectures.Wikipedia.DescartesNumber

/-! Counting original Descartes numbers by positive square roots of their ordinary factors. -/

set_option pp.fullNames true

open Finset
open scoped ArithmeticFunction.sigma
namespace DescartesNumber.SpoofDensity

noncomputable def originalNumbers (X : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 X).filter IsDescartesNumber

theorem core_square {m w : ℕ} (h : IsDescartesFactorization m w) : IsSquare m := by
  obtain ⟨_,odd,_,eq⟩ := h
  obtain ⟨om,ow⟩ := Nat.odd_mul.mp odd
  apply QuasiperfectNumbers.DivisorSpacing.square_of_odd_of_odd_sigma m om
  rcases Nat.even_or_odd (σ 1 m) with even|yes
  · exfalso
    obtain ⟨k,hk⟩ := even
    obtain ⟨v,hv⟩ := ow
    have e : Even (m*w) := by
      refine ⟨k*(v+1),?_⟩
      rw [hk,hv] at eq
      rw [hv]
      nlinarith only [eq]
    exact (Nat.not_even_iff_odd.mpr odd) e
  · exact yes

theorem original_count_le_roots (X : ℕ) :
    (originalNumbers X).card ≤ (rootPopulation 2 X.sqrt).card := by
  classical
  let f := fun a : ℕ => a^2*(σ 1 (a^2)/deficit (a^2))
  have sub : originalNumbers X ⊆ (rootPopulation 2 X.sqrt).image f := by
    intro n hn
    obtain ⟨iv,m,w,nw,hw⟩ := mem_filter.mp hn
    obtain ⟨a,ha⟩ := core_square hw
    have ma : m=a^2 := by simpa only [pow_two] using ha
    have wp : 0<w := by have := hw.1.1;omega
    have mp : 0 < m := by by_contra! e; have h := hw.2.1;simp [Nat.eq_zero_of_le_zero e] at h
    have data := deficit_data mp hw.2.2.2
    have eqw : σ 1 m/deficit m=w := by
      rw [←data.2.1,Nat.mul_div_cancel_left _ data.1]
    have ax : a≤X.sqrt := Nat.le_sqrt'.mpr ((by simpa only [←ma] using
      (Nat.le_mul_of_pos_right m wp) : a^2 ≤ m*w).trans (nw ▸ (mem_Icc.mp iv).2))
    have ap : 0<a := by by_contra! zero;simp [ma,Nat.eq_zero_of_le_zero zero] at mp
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_Icc.mpr ⟨ap,ax⟩,
      ⟨w,wp,ma ▸ hw.2.2.2⟩⟩,by dsimp [f]; rw [←ma,eqw,nw]⟩
  exact (card_le_card sub).trans card_image_le

#print axioms DescartesNumber.SpoofDensity.core_square
#print axioms DescartesNumber.SpoofDensity.original_count_le_roots
end DescartesNumber.SpoofDensity
