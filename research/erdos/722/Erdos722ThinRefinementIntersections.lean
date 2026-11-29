import Erdos722RelativeRefinementIntersections

/-! Prescribing the set of surviving blocks by its intersections with the master blocks. -/
namespace Erdos722.BlockRefinements.Model
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V] {t k m : ℕ} (M : Model V t k m)

theorem relative_table_inter (j : M.master) (u g : Equiv.Perm (Fin m)) :
    M.table j u ∩ M.table j (g.trans u) =
      transport (u.toEmbedding.trans (carrierEmbedding j.val (M.design.1 _ j.property)))
        (M.pattern ∩ M.pattern.map g.finsetCongr.toEmbedding) := by
  rw [M.composed_table]
  unfold table transport
  rw [map_inter]

/-- Prescribe any set containing at most one reference block from each carrier. -/
theorem prescribe_thin_intersection (u : M.Word) (S : Finset (Finset V)) (sub : S⊆M.blocks u)
    (thin : ∀ j,(M.table j (u j) ∩ S).card≤1)
    (zero : ∃ g : Equiv.Perm (Fin m), M.pattern ∩ M.pattern.map g.finsetCongr.toEmbedding=∅)
    (one : ∀ B∈M.pattern, ∃ g : Equiv.Perm (Fin m),
      M.pattern ∩ M.pattern.map g.finsetCongr.toEmbedding={B}) :
    ∃ w : M.Word, M.blocks u ∩ M.blocks w=S := by
  have can (j : M.master) : ∃ g : Equiv.Perm (Fin m),
      M.table j (u j) ∩ M.table j g=M.table j (u j) ∩ S := by
    by_cases empty : M.table j (u j) ∩ S=∅
    · obtain ⟨g,hg⟩ := zero
      exact ⟨g.trans (u j),by rw [M.relative_table_inter,empty,hg];rfl⟩
    · have single : (M.table j (u j) ∩ S).card=1 := by
        have h := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
        exact Nat.le_antisymm (thin j) h
      obtain ⟨C,hC⟩ := card_eq_one.mp single
      have mem : C∈M.table j (u j) := (mem_inter.mp (hC ▸ mem_singleton_self C)).1
      obtain ⟨B,hB,rfl⟩ := mem_transport.mp mem
      obtain ⟨g,hg⟩ := one B hB
      refine ⟨g.trans (u j),?_⟩
      rw [M.relative_table_inter,hg,hC]
      simp [transport,mapEmbedding_apply]
  choose w hw using can
  refine ⟨w,?_⟩
  ext C
  have localize (h : C∈M.blocks u) : C∈M.blocks w ↔ C∈S := by
    obtain ⟨P,hP,hC⟩ := mem_biUnion.mp h
    let j : M.master := ⟨P,hP⟩
    have inTable : C∈M.table j (u j) := by simpa only [layers,dif_pos hP,j] using hC
    have e := (M.table_inter_blocks j (u j) w).trans (hw j)
    have e' : C∈M.table j (u j) ∩ M.blocks w ↔ C∈M.table j (u j) ∩ S := by rw [e]
    simpa only [mem_inter,inTable,true_and] using e'
  exact ⟨fun h => (localize (mem_inter.mp h).1).mp (mem_inter.mp h).2,
    fun h => mem_inter.mpr ⟨sub h,(localize (sub h)).mpr h⟩⟩

#print axioms relative_table_inter
#print axioms prescribe_thin_intersection
end
end Erdos722.BlockRefinements.Model
