import Erdos28LayeredStateRectangles

/-! An asymptotic basis supplies a square-root lower bound in every
sufficiently large initial interval. Combining it with the rectangle
estimate gives a finite lower bound on the intermediate state width. -/

open Finset AdditiveCombinatorics Erdos28PaddedDigitRectangles Erdos28LayeredStateRectangles
open scoped Pointwise

namespace Erdos28WindowCoverWidth

theorem coverage_volume (A : Set ℕ) (X C : ℕ) (cover : ∀ z,C≤z → z∈A+A) :
    X ≤ C+(window A X).card^2 := by
  classical
  let W := window A X
  have sub : Ico C X ⊆ (W ×ˢ W).image (fun z => z.1+z.2) := by
    intro z hz
    obtain ⟨lo,hi⟩ := mem_Ico.mp hz
    obtain ⟨a,ha,b,hb,rfl⟩ := cover z lo
    change a+b<X at hi
    exact mem_image.mpr ⟨(a,b),mem_product.mpr
      ⟨mem_window.mpr ⟨by omega,ha⟩,mem_window.mpr ⟨by omega,hb⟩⟩,rfl⟩
  have h := (card_le_card sub).trans card_image_le
  rw [Nat.card_Ico,show (W ×ˢ W).card=W.card^2 by simpa only [sq] using Finset.card_product W W] at h
  change X-C ≤ (window A X).card^2 at h
  omega

variable {B n : ℕ} {Q : Type*} [Fintype Q]

theorem cover_width (P : Program B n Q) (A : Set ℕ) (C : ℕ) (cover : ∀ z,C≤z → z∈A+A)
    (recognizes : ∀ x,number x∈A ↔ ∃ σ,run P σ x)
    (h : ℕ) (cap : ∀ z < 2*B^(n+1),sumRep A z < 2^(h+1)) (hb : 1 ≤ B) :
    B^(n+1) ≤ C+((Fintype.card Q)^n * B^h)^2 :=
  (coverage_volume A _ C cover).trans
    (Nat.add_le_add_left (Nat.pow_le_pow_left (width_bound P A recognizes h cap hb) 2) C)

theorem polynomial_width {B h : ℕ} (P : Program B (4*h+3) Q) (A : Set ℕ)
    (C : ℕ) (cover : ∀ z,C≤z → z∈A+A)
    (recognizes : ∀ x,number x∈A ↔ ∃ σ,run P σ x)
    (cap : ∀ z < 2*B^(4*h+4),sumRep A z < 2^(h+1))
    (hb : 1 ≤ B) (large : 2*C ≤ B^(4*h+4)) :
    B^(h+2) ≤ 2*(Fintype.card Q)^(4*h+3) := by
  let w := (Fintype.card Q)^(4*h+3)
  have main : B^(4*h+4) ≤ C+(w*B^h)^2 := cover_width P A C cover recognizes h cap hb
  have bpos : 0 < (B^h)^2 := by positivity
  have factor : B^(4*h+4)=(B^(h+2))^2*(B^h)^2 := by
    rw [←pow_mul,←pow_mul,←pow_add]
    congr 1
    omega
  rw [factor,mul_pow] at main
  rw [factor] at large
  have small : (B^(h+2))^2 ≤ 2*w^2 := by
    apply Nat.le_of_mul_le_mul_right (c:=(B^h)^2) _ bpos
    nlinarith only [main,large]
  change B^(h+2) ≤ 2*w
  by_contra! bad
  nlinarith only [small,bad,Nat.mul_self_lt_mul_self bad]

end Erdos28WindowCoverWidth
