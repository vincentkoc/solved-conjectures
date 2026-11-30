import Green51PuncturedBinaryPlanes
import Green51HalfFamilyExclusion

/-! # Counting affine planes that contain every missed direction -/

open scoped Pointwise

namespace Green51OmissionHyperplaneWindow
open Finset Green51GrowingOmissionLaw Green53BasisHoles Module
open scoped Classical

noncomputable def planes (d : ℕ) : Finset (Finset (Cube d)) :=
  (((univ : Finset (Form d)).erase 0) ×ˢ (univ : Finset Bit)).image (fun z => fibre z.1 z.2)

def enclosed {d : ℕ} (D : Finset (Cube d)) : Prop := ∃ H∈planes d,D⊆H

theorem enclosed_iff {d : ℕ} (D : Finset (Cube d)) :
    enclosed D ↔ ∃ (f : Form d) (c : Bit), f≠0 ∧ ∀ x∈D,f x=c := by
  constructor
  · rintro ⟨H,hH,sub⟩
    obtain ⟨⟨f,c⟩,mem,rfl⟩ := mem_image.mp hH
    exact ⟨f,c,(mem_erase.mp (mem_product.mp mem).1).1,fun x hx => (mem_filter.mp (sub hx)).2⟩
  · rintro ⟨f,c,hn,h⟩
    refine ⟨fibre f c,mem_image.mpr ⟨(f,c),mem_product.mpr ⟨by simp [hn],mem_univ c⟩,rfl⟩,?_⟩
    exact fun x hx => mem_filter.mpr ⟨mem_univ _,h x hx⟩

theorem small_enclosed {d : ℕ} (D : Finset (Cube d)) (size : D.card<d) : enclosed D := by
  let W := Submodule.span Bit (D : Set (Cube d))
  have low : finrank Bit W<finrank Bit (Cube d) := by
    rw [show finrank Bit (Cube d)=d from finrank_fin_fun ..]
    exact (finrank_span_finset_le_card (R:=Bit) D).trans_lt size
  have proper : W<⊤ := lt_top_iff_ne_top.mpr (fun eq => by rw [eq,finrank_top] at low; exact (lt_irrefl _ low))
  obtain ⟨f,ne,ker⟩ := W.exists_le_ker_of_lt_top proper
  exact (enclosed_iff D).mpr ⟨f,0,ne,fun _ hx => ker (Submodule.subset_span hx)⟩

theorem plane_family_tail {p : ℝ} (lo : 0≤p) (hi : p≤1) (n s : ℕ) :
    expect p (sites n) (fun D => if enclosed D ∧ s≤D.card then (1:ℝ) else 0) ≤
      (2:ℝ)^(n+2)*2*(2/2^s) := by
  have bound (H : Finset (Cube (n+2))) (mh : H∈planes (n+2)) :
      ((sites n)∩H).card≤((sites n)\H).card+1 := by
    obtain ⟨⟨f,c⟩,mem,rfl⟩ := mem_image.mp mh
    exact punctured_balance (mem_erase.mp (mem_product.mp mem).1).1 c
  have card : (planes (n+2)).card≤2^(n+2)*2 := by
    calc _ ≤ _ := card_image_le
         _ ≤ _ := by
           rw [card_product,card_univ,show Fintype.card Bit=2 by decide]
           exact Nat.mul_le_mul_right 2 ((card_le_card (erase_subset 0 univ)).trans
             (by rw [card_univ,forms_card]))
  have same : (fun D : Finset (Cube (n+2)) => if enclosed D ∧ s≤D.card then (1:ℝ) else 0) =
      fun D => if (∃ B∈planes (n+2),D⊆B) ∧ s≤D.card then 1 else 0 := by
    funext D; split_ifs <;> simp_all [enclosed]
  rw [same]
  refine (family_tail lo hi (sites n) (planes (n+2)) bound s).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast card

end Green51OmissionHyperplaneWindow

#print axioms Green51OmissionHyperplaneWindow.enclosed_iff
#print axioms Green51OmissionHyperplaneWindow.small_enclosed
#print axioms Green51OmissionHyperplaneWindow.plane_family_tail
