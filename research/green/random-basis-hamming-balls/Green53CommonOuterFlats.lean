import Mathlib

/-! # Translating a prescribed direction away from several small sets -/

open scoped Pointwise

open Finset
namespace Green53BasisHoles

theorem translate_avoids_union {X I : Type*} [AddCommGroup X] [DecidableEq X]
    (F H : Finset X) (rows : Finset I) (B : I → Finset X)
    (small : H.card * (∑ i ∈ rows, (B i).card) < F.card) :
    ∃ x ∈ F, ∀ h ∈ H, ∀ i ∈ rows, x+h ∉ B i := by
  classical
  let spoiled := H.biUnion fun h => rows.biUnion fun i => (B i).image (fun y => y-h)
  have upper : spoiled.card ≤ H.card * (∑ i ∈ rows, (B i).card) := by
    calc
      _ ≤ ∑ h ∈ H, (rows.biUnion fun i => (B i).image (fun y => y-h)).card := card_biUnion_le
      _ ≤ ∑ _h ∈ H, ∑ i ∈ rows, (B i).card := by
        apply sum_le_sum
        intro h _
        exact card_biUnion_le.trans (sum_le_sum fun i _ => card_image_le)
      _ = _ := by simp
  obtain ⟨x,hx,hgood⟩ := exists_mem_notMem_of_card_lt_card (upper.trans_lt small)
  refine ⟨x,hx,?_⟩
  intro h hh i hi hit
  exact hgood (mem_biUnion.mpr ⟨h,hh,mem_biUnion.mpr ⟨i,hi,mem_image.mpr ⟨x+h,hit,by simp⟩⟩⟩)

end Green53BasisHoles

#print axioms Green53BasisHoles.translate_avoids_union
