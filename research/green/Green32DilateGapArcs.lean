import Green32AffineWindowOverlap
import FormalConjectures.GreensOpenProblems.«32»

/-! # Cyclic progression gaps and the modular window overlap estimate -/

namespace Green32DilateGapArcs

open scoped Pointwise
open Finset Green32ModularShortLines Green32GapWindowCells Green32ShortRatioCatalogue

def arc {p : ℕ} (d a : ZMod p) (L : ℕ) : Finset (ZMod p) :=
  (range L).image (fun i : ℕ => a+d*(i:ZMod p))

theorem gap_iff {p : ℕ} (A : Finset (ZMod p)) (c : (ZMod p)ˣ) (L : ℕ) :
    Green32.HasGap (c • A) L ↔ ∃ a : ZMod p, Disjoint A (arc (↑c⁻¹) a L) := by
  classical
  change (∃ x : ZMod p, ∀ i : ℕ, i<L → x+(i:ZMod p)∉c • A) ↔ _
  constructor
  · rintro ⟨x,h⟩
    refine ⟨(↑c⁻¹:ZMod p)*x,disjoint_left.mpr ?_⟩
    intro y hy hit
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hit
    apply h i (mem_range.mp hi)
    apply Finset.mem_smul_finset.mpr
    refine ⟨_,hy,?_⟩
    change (↑c:ZMod p)*(_+_)=_
    simp [mul_add,← mul_assoc]
  · rintro ⟨a,h⟩
    refine ⟨(↑c:ZMod p)*a,?_⟩
    intro i hi hit
    obtain ⟨y,hy,eq⟩ := Finset.mem_smul_finset.mp hit
    change (↑c:ZMod p)*y=(↑c:ZMod p)*a+(i:ZMod p) at eq
    apply disjoint_left.mp h hy
    refine mem_image.mpr ⟨i,mem_range.mpr hi,?_⟩
    have hh := congrArg (fun t : ZMod p => (↑c⁻¹:ZMod p)*t) eq
    simpa [mul_add,← mul_assoc] using hh.symm

theorem overlap {p L s D : ℕ} [Fact p.Prime] (d e a b : ZMod p) (nz : e≠0)
    (small : 2*s^2 < p) (cut : D<p) (outside : d/e∉ratios p D) :
    ((arc d a L) ∩ (arc e b L)).card ≤ (L/(s+1)+1)^2*(s/(D+1)+1) := by
  classical
  let I := Icc (0:ℤ) (L:ℤ)
  let S := (I ×ˢ I).filter (onLine p (d/e) ((a-b)/e))
  let f (v : Point) := a+d*(v.1:ZMod p)
  have cover : arc d a L ∩ arc e b L ⊆ S.image f := by
    intro w hw
    obtain ⟨i,hi,iw⟩ := mem_image.mp (mem_inter.mp hw).1
    obtain ⟨j,hj,jw⟩ := mem_image.mp (mem_inter.mp hw).2
    refine mem_image.mpr ⟨((i:ℤ),(j:ℤ)), mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,?_⟩,?_⟩
    · exact mem_Icc.mpr ⟨by positivity,by change (i:ℤ) ≤ L; exact_mod_cast (mem_range.mp hi).le⟩
    · exact mem_Icc.mpr ⟨by positivity,by change (j:ℤ) ≤ L; exact_mod_cast (mem_range.mp hj).le⟩
    · change ((j:ℤ):ZMod p) = (a-b)/e + (d/e)*((i:ℤ):ZMod p)
      push_cast
      field_simp [nz]
      linear_combination jw-iw
    · simpa [f] using iw
  apply (card_le_card cover).trans ((card_image_le).trans ?_)
  apply Green32AffineWindowOverlap.count_window (r := d/e) (t := (a-b)/e) S _ _ small cut outside
  · intro u hu
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hu).1
    simpa [Green32GapWindowCells.box] using And.intro (mem_Icc.mp hx) (mem_Icc.mp hy)
  · intro u hu
    exact (mem_filter.mp hu).2

end Green32DilateGapArcs

#print axioms Green32DilateGapArcs.gap_iff
#print axioms Green32DilateGapArcs.overlap
