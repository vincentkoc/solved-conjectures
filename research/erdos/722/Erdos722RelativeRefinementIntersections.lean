import Erdos722RefinementWordDesigns

/-! Exact intersections of independent block refinements, relative to any word. -/
namespace Erdos722.BlockRefinements.Model
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V] {t k m : ℕ} (M : Model V t k m)

theorem table_inter_blocks (j : M.master) (g : Equiv.Perm (Fin m)) (w : M.Word) :
    M.table j g ∩ M.blocks w = M.table j g ∩ M.table j (w j) := by
  ext C
  simp only [mem_inter]
  refine and_congr_right fun hc => ?_
  change C∈M.master.biUnion (M.layers w) ↔ _
  constructor
  · intro h
    obtain ⟨P,hP,hC⟩ := mem_biUnion.mp h
    have a := (M.table_local j g).1 C hc
    have b := (M.layers_local w hP).1 C hC
    have e := unique_carrier M.design (a.2.symm ▸ M.order) j.property hP a.1 b.1
    subst P
    simpa only [layers,dif_pos j.property] using hC
  · intro h
    apply mem_biUnion.mpr
    exact ⟨j.val,j.property,by simpa only [layers,dif_pos j.property] using h⟩

omit [DecidableEq V] in
theorem composed_table (j : M.master) (g u : Equiv.Perm (Fin m)) :
    M.table j (g.trans u) =
      transport (u.toEmbedding.trans (carrierEmbedding j.val (M.design.1 _ j.property)))
        (M.pattern.map g.finsetCongr.toEmbedding) := by
  unfold table transport
  rw [map_map]
  congr 1
  apply Function.Embedding.ext
  intro S
  change S.map _=(S.map g.toEmbedding).map _
  rw [map_map]
  rfl

theorem relative_table_count (j : M.master) (u g : Equiv.Perm (Fin m)) :
    (M.table j u ∩ M.table j (g.trans u)).card =
      (M.pattern ∩ M.pattern.map g.finsetCongr.toEmbedding).card := by
  rw [M.composed_table]
  unfold table transport
  rw [← map_inter,card_map]

theorem prescribe_local_counts (u : M.Word) (a : M.master → ℕ)
    (can : ∀ j, ∃ g : Equiv.Perm (Fin m),
      (M.pattern ∩ M.pattern.map g.finsetCongr.toEmbedding).card = a j) :
    ∃ w : M.Word, (∀ j,(M.table j (u j) ∩ M.blocks w).card=a j) ∧
      (M.blocks u ∩ M.blocks w).card=∑ j,a j := by
  choose g hg using can
  let w : M.Word := fun j => (g j).trans (u j)
  have localCount (j : M.master) :
      (M.table j (u j) ∩ M.blocks w).card=a j := by
    rw [M.table_inter_blocks]
    exact (M.relative_table_count j (u j) (g j)).trans (hg j)
  exact ⟨w,localCount,(M.common_blocks u (M.blocks w)).trans (sum_congr rfl fun j _ => localCount j)⟩

#print axioms table_inter_blocks
#print axioms composed_table
#print axioms relative_table_count
#print axioms prescribe_local_counts
end
end Erdos722.BlockRefinements.Model
