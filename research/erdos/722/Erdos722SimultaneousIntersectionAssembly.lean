import Erdos722ThinRefinementIntersections

/-! Recover an intersection of two refinements from the named reference blocks in each carrier. -/
namespace Erdos722.BlockRefinements.Model
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V] {t k m : ℕ} (M : Model V t k m)

theorem exists_table_of_mem (u : M.Word) {C : Finset V} (hc : C∈M.blocks u) :
    ∃ j : M.master, C∈M.table j (u j) := by
  obtain ⟨P,hP,hC⟩ := mem_biUnion.mp hc
  exact ⟨⟨P,hP⟩,by simpa only [layers,dif_pos hP] using hC⟩

theorem table_subset_word (u : M.Word) (j : M.master) : M.table j (u j) ⊆ M.blocks u := by
  intro C hc
  exact mem_biUnion.mpr ⟨j.val,j.property,by simpa only [layers,dif_pos j.property] using hc⟩

theorem assemble_intersection (u v base : M.Word) (S : Finset (Finset V)) (sub : S⊆M.blocks base)
    (eq : ∀ j, M.table j (u j) ∩ M.table j (v j) = M.table j (base j) ∩ S) :
    M.blocks u ∩ M.blocks v = S := by
  ext C
  constructor
  · intro h
    obtain ⟨hu,hv⟩ := mem_inter.mp h
    obtain ⟨j,hj⟩ := M.exists_table_of_mem u hu
    have both := mem_inter.mpr ⟨hj,hv⟩
    rw [M.table_inter_blocks,eq j] at both
    exact (mem_inter.mp both).2
  · intro h
    obtain ⟨j,hj⟩ := M.exists_table_of_mem base (sub h)
    have both := mem_inter.mpr ⟨hj,h⟩
    rw [←eq j] at both
    exact mem_inter.mpr ⟨M.table_subset_word u j (mem_inter.mp both).1,
      M.table_subset_word v j (mem_inter.mp both).2⟩

theorem two_composed_tables (j : M.master) (u g h : Equiv.Perm (Fin m)) :
    M.table j (g.trans u) ∩ M.table j (h.trans u) =
      transport (u.toEmbedding.trans (carrierEmbedding j.val (M.design.1 _ j.property)))
        (M.pattern.map g.finsetCongr.toEmbedding ∩ M.pattern.map h.finsetCongr.toEmbedding) := by
  rw [M.composed_table,M.composed_table]
  unfold transport
  rw [map_inter]

#print axioms assemble_intersection
#print axioms two_composed_tables
end
end Erdos722.BlockRefinements.Model
