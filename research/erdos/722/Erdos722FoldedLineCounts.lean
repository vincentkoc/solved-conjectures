import Erdos722FoldedFiniteFields
import Erdos722FoldedSystemCover

/-! The multiplicity-five stratum is itself a complete line design when it exists. -/

namespace Erdos722.FoldedSystems
open Finset OnePoint
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K] [CharP K 2]

omit [Field K] [CharP K 2] [Fintype K] in
private theorem ordered_quartet {B : Finset K} (hc : B.card = 4) {a b : K}
    (ha : a ∈ B) (hb : b ∈ B) (hab : a ≠ b) :
    ∃ c d : K, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ B = {a,b,c,d} := by
  have hb' : b ∈ B.erase a := mem_erase.mpr ⟨hab.symm,hb⟩
  have he : ((B.erase a).erase b).card = 2 := by
    rw [card_erase_of_mem hb',card_erase_of_mem ha,hc]
  obtain ⟨c,d,hcd,he⟩ := card_eq_two.mp he
  have hx {x : K} (h : x ∈ ({c,d} : Finset K)) : x ≠ b ∧ x ≠ a := by
    rw [← he] at h
    exact ⟨(mem_erase.mp h).1, (mem_erase.mp (mem_erase.mp h).2).1⟩
  have h₁ := hx (x := c) (by simp)
  have h₂ := hx (x := d) (by simp)
  refine ⟨c,d,h₁.2.symm,h₂.2.symm,h₁.1.symm,h₂.1.symm,hcd,?_⟩
  rw [← he,insert_erase hb',insert_erase ha]

omit [Fintype K] in
theorem line_conjugate (a u z : K) : fourLine a u (z+1) = fourLine a u z := by
  have h : a+u+u*(z+1) = a+u*z := by linear_combination u*(CharP.cast_eq_zero K 2)
  have h' : a+u*(z+1) = a+u+u*z := by ring
  unfold fourLine
  rw [h,h']
  ext x
  simp [or_comm]

/-- Any ordered edge of a fivefold block recovers it, using either primitive cube root. -/
theorem reconstruct_line {B : Finset K} (hc : B.card = 4) (hf : (labels B).card = 5)
    {a b : K} (ha : a ∈ B) (hb : b ∈ B) (hab : a ≠ b) {z : K} (hz : z^2+z+1 = 0) :
    B = fourLine a (b-a) z := by
  obtain ⟨c,d,hac,had,hbc,hbd,hcd,rfl⟩ := ordered_quartet hc ha hb hab
  obtain ⟨h₁,h₂⟩ := (five_iff_coefficients hab hac had hbc hbd hcd).mp hf
  let u := b-a
  let w := (c-a)/u
  have hu : u ≠ 0 := sub_ne_zero.mpr hab.symm
  have hb' : a+u = b := by dsimp [u]; ring
  have hw : u*w = c-a := by dsimp [w]; field_simp
  have hc' : a+u*w = c := by rw [hw]; ring
  have hd' : a+u+u*w = d := by rw [hw]; exact ((affine_last _ _ _ _).mp h₁).symm
  have he := (affine_coefficients a u (u*w)).2
  rw [hd',hc',hb',h₂] at he
  have hr : w^2+w+1 = 0 := (mul_eq_zero.mp (show u^2*(w^2+w+1) = 0 by
    linear_combination -he)).resolve_left (pow_ne_zero 2 hu)
  have shape : ({a,b,c,d} : Finset K) = fourLine a u w := by
    unfold fourLine
    rw [hd',hc',hb']
  rcases (two_cube_roots hz w).mp hr with heq|heq
  · simpa [heq] using shape
  · simpa only [heq,line_conjugate] using shape

noncomputable def fiveFamily (K : Type*) [Field K] [Fintype K] [DecidableEq K] : Finset (Finset K) := by
  classical
  exact univ.filter fun B ↦ B.card = 4 ∧ (labels B).card = 5

omit [CharP K 2] in
theorem mem_fiveFamily (B : Finset K) : B ∈ fiveFamily K ↔ B.card = 4 ∧ (labels B).card = 5 := by
  classical
  simp [fiveFamily]

theorem five_design (h : 3 ∣ Fintype.card K - 1) : (fiveFamily K).IsBlockDesign 2 4 := by
  obtain ⟨z,hz⟩ := (cube_roots_iff (K := K)).mpr h
  have h₁ := ((cube_root_criteria _).mp hz).2
  have h₀ : z ≠ 0 := by rintro rfl; simp at hz
  have hm : 1+z ≠ 0 := fun hh ↦ h₁ (CharTwo.add_eq_zero.mp hh).symm
  refine ⟨fun B hB ↦ ((mem_fiveFamily B).mp hB).1, ?_⟩
  intro S hS
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hS
  let L := fourLine a (b-a) z
  have hu : b-a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hc : L.card = 4 := cardinal_four_line hu h₀ h₁ hm
  have hb : a+(b-a) = b := by ring
  have haL : a ∈ L := by simp [L,fourLine]
  have hbL : b ∈ L := by simp [L,fourLine,hb]
  refine ⟨L,⟨(mem_fiveFamily L).mpr ⟨hc,(five_iff_line _ hc).mpr ⟨a,b-a,z,hu,hz,rfl⟩⟩,
    Finset.insert_subset haL (Finset.singleton_subset_iff.mpr hbL)⟩,?_⟩
  rintro B ⟨hf,hsub⟩
  obtain ⟨hc,hf⟩ := (mem_fiveFamily B).mp hf
  exact reconstruct_line hc hf (hsub (by simp)) (hsub (by simp)) hab hz

#print axioms reconstruct_line
#print axioms five_design
end Erdos722.FoldedSystems
