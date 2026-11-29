import Erdos722FixedSubsystemPacking

/-! A block with exactly one unmarked point forces a distinct free point
for every copy in a packing fixing the marked set. -/
namespace Erdos722.CyclicPacking
open Finset Equiv SubsystemPacking RefinementPacking
open scoped Classical
noncomputable section

theorem one_free_upper_bound {v t k : ℕ} {D : DesignFamily v} {U : Finset (Fin v)}
    {W : Finset (DesignFamily v)} (P : RootedPacking D U W t k) {A : Finset (Fin v)}
    (inD : A∈D) (single : (A\U).card=1) : W.card≤v-U.card := by
  obtain ⟨x,eq⟩ := card_eq_one.mp single
  have xmem : x∈A\U := eq ▸ mem_singleton_self x
  obtain ⟨xa,xu⟩ := mem_sdiff.mp xmem
  have reps (H : W) := P.labelled H.val H.property
  choose g fixed rel using reps
  have outside (H : W) : g H x∉U := by
    intro hit
    exact xu ((g H).injective (fixed H _ hit) ▸ hit)
  let key (H : W) : FreePoints U := ⟨g H x,outside H⟩
  have inj : Function.Injective key := by
    intro H J same
    apply Subtype.ext
    by_contra diff
    have agree : A.map (g H).toEmbedding=A.map (g J).toEmbedding := by
      rw [map_eq_image,map_eq_image]
      apply image_congr
      intro y hy
      by_cases inside : y∈U
      · exact (fixed H y inside).trans (fixed J y inside).symm
      · have m : y∈({x}:Finset (Fin v)) := eq ▸ mem_sdiff.mpr ⟨hy,inside⟩
        exact mem_singleton.mp m ▸ congrArg Subtype.val same
    have hit (K : W) : A.map (g K).toEmbedding∈K.val := by
      rw [←rel K]
      exact mem_map.mpr ⟨A,inD,rfl⟩
    have both : A.map (g H).toEmbedding∈H.val∩J.val := mem_inter.mpr ⟨hit H,agree ▸ hit J⟩
    rw [P.exact_inter _ H.property _ J.property diff] at both
    exact outside H ((mem_filter.mp both).2 (mem_map.mpr ⟨x,xa,rfl⟩))
  have bound := Fintype.card_le_of_injective key inj
  simpa only [Fintype.card_coe,freePoints_card,Fintype.card_fin] using bound

#print axioms one_free_upper_bound
end
end Erdos722.CyclicPacking
