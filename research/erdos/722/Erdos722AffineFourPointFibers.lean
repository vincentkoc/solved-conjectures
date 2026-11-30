import Erdos722ProjectiveHoleCharts

/-! Complete quadruple systems from affine sums over binary fields. -/

namespace Erdos722.HoleGeometry
open OnePoint Matrix Finset
variable {K V : Type*} [Field K] [CharP K 2]

/-- All affine four-sets with coordinate sum zero. -/
noncomputable def affineFamily [Fintype V] (e : V ≃ K) : Finset (Finset V) := by
  classical
  exact univ.filter fun B ↦ B.card = 4 ∧ ∑ x ∈ B, e x = 0

omit [CharP K 2] in
theorem mem_affineFamily [Fintype V] (e : V ≃ K) (B : Finset V) :
    B ∈ affineFamily e ↔ B.card = 4 ∧ ∑ x ∈ B, e x = 0 := by
  classical
  simp [affineFamily]

theorem affine_isBlockDesign [Fintype V] (e : V ≃ K) : (affineFamily e).IsBlockDesign 3 4 := by
  classical
  refine ⟨fun B h ↦ ((mem_affineFamily e B).mp h).1, ?_⟩
  intro S hS
  let w := e.symm (∑ i ∈ S, e i)
  have hw : e w = ∑ i ∈ S, e i := e.apply_symm_apply _
  have outside : w ∉ S := by
    obtain ⟨x,y,z,hxy,hxz,hyz,he⟩ := card_eq_three.mp hS
    have hs : e w = e x + e y + e z := by
      simpa [he,hxy,hxz,hyz,add_assoc] using hw
    have excl (i j k : K) (h : j ≠ k) : i+j+k ≠ i := by
      intro hh
      apply h
      apply CharTwo.add_eq_zero.mp
      apply add_left_cancel (a := i)
      simpa only [add_assoc, add_zero] using hh
    rw [he, mem_insert, mem_insert, mem_singleton]
    rintro (h|h|h)
    · exact excl _ _ _ (e.injective.ne hyz) (hs.symm.trans (congrArg e h))
    · apply excl (e y) (e x) (e z) (e.injective.ne hxz)
      rw [add_comm (e y) (e x), ← hs, h]
    · apply excl (e z) (e x) (e y) (e.injective.ne hxy)
      rw [add_assoc, add_comm (e z), ← hs, h]
  refine ⟨insert w S, ⟨(mem_affineFamily e _).mpr ⟨by simp [outside,hS], ?_⟩, subset_insert _ _⟩, ?_⟩
  · rw [sum_insert outside, hw, CharTwo.add_self_eq_zero]
  · rintro B ⟨hB,hsub⟩
    obtain ⟨h4,hsum⟩ := (mem_affineFamily e B).mp hB
    obtain ⟨v,hv,rfl⟩ := exists_eq_insert_iff.mpr ⟨hsub, by omega⟩
    rw [sum_insert hv, CharTwo.add_eq_zero] at hsum
    rw [e.injective (hsum.trans hw.symm)]

#print axioms affine_isBlockDesign
end Erdos722.HoleGeometry
