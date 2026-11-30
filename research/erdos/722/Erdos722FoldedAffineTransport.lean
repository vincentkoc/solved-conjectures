import Erdos722FoldedSystemCover

/-! Affine changes of coordinates act on all finite labels at once. -/

namespace Erdos722.FoldedSystems
open OnePoint Finset
variable {K : Type*} [Field K]

def affinePerm (u b : K) (hu : u ≠ 0) : K ≃ K where
  toFun x := u*x+b
  invFun y := (y-b)/u
  left_inv x := by field_simp; ring
  right_inv y := by field_simp; ring

variable [Fintype K] [DecidableEq K]

omit [DecidableEq K] in
theorem affine_row_finite (B : Finset K) (t u b : K) (hu : u ≠ 0) :
    B.map (affinePerm u b hu).toEmbedding ∈ row (↑(u*t+b) : OnePoint K) ↔ B ∈ row (↑t : OnePoint K) := by
  rw [mem_row, mem_row, card_map, sum_map]
  have trans (x : K) : coordinates (↑(u*t+b)) (affinePerm u b hu x) = u⁻¹*coordinates (↑t) x := by
    change (u*x+b-(u*t+b))⁻¹ = u⁻¹*(x-t)⁻¹
    rw [show u*x+b-(u*t+b) = u*(x-t) by ring, mul_inv_rev,mul_comm]
  change _ ∧ ∑ x ∈ B, coordinates (↑(u*t+b)) (affinePerm u b hu x) = 0 ↔ _
  simp_rw [trans]
  rw [← mul_sum, mul_eq_zero, or_iff_right (inv_ne_zero hu)]

omit [Fintype K] [DecidableEq K] in
theorem two_point_map {s t a c : K} (hst : s ≠ t) (hac : a ≠ c) :
    ∃ u b : K, u ≠ 0 ∧ u*s+b = a ∧ u*t+b = c := by
  let u := (c-a)/(t-s)
  have hu : u ≠ 0 := div_ne_zero (sub_ne_zero.mpr hac.symm) (sub_ne_zero.mpr hst.symm)
  refine ⟨u,a-u*s,hu,by ring,?_⟩
  dsimp [u]
  field_simp [sub_ne_zero.mpr hst.symm]
  ring

noncomputable def overlap (s t : OnePoint K) : ℕ := by
  classical
  exact ((row s) ∩ (row t)).card

theorem finite_pair_transitive {s t a c : K} (hst : s ≠ t) (hac : a ≠ c) :
    overlap (↑s : OnePoint K) (↑t : OnePoint K) = overlap (↑a : OnePoint K) (↑c : OnePoint K) := by
  classical
  obtain ⟨u,b,hu,ha,hc⟩ := two_point_map hst hac
  subst a
  subst c
  let g := affinePerm u b hu
  unfold overlap
  apply card_bij' (fun B _ ↦ g.finsetCongr B) (fun B _ ↦ g.finsetCongr.symm B)
  · intro B hB
    exact mem_inter.mpr ⟨(affine_row_finite B s u b hu).mpr (mem_inter.mp hB).1,
      (affine_row_finite B t u b hu).mpr (mem_inter.mp hB).2⟩
  · intro B hB
    have back (v : K) (hv : B ∈ row (↑(u*v+b) : OnePoint K)) :
        g.finsetCongr.symm B ∈ row (↑v : OnePoint K) := by
      apply (affine_row_finite _ v u b hu).mp
      change g.finsetCongr (g.finsetCongr.symm B) ∈ _
      rwa [g.finsetCongr.apply_symm_apply]
    exact mem_inter.mpr ⟨back s (mem_inter.mp hB).1,back t (mem_inter.mp hB).2⟩

  · exact fun B _ ↦ g.finsetCongr.symm_apply_apply B
  · exact fun B _ ↦ g.finsetCongr.apply_symm_apply B

#print axioms affine_row_finite
#print axioms finite_pair_transitive
end Erdos722.FoldedSystems
