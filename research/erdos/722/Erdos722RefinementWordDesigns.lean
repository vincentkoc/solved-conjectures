import Erdos722RefinementExpectedOverlap

/-! # A word of local permutations gives an ordinary Steiner system on the master points -/
namespace Erdos722.BlockRefinements
open Finset
noncomputable section
variable {V : Type*} {t k m : ℕ}

/-- The master and local designs use the same strength. Each letter relabels one copy of the local design. -/
structure Model (V : Type*) (t k m : ℕ) where
  master : Finset (Finset V)
  design : master.IsBlockDesign t m
  pattern : Finset (Finset (Fin m))
  inner : pattern.IsBlockDesign t k
  order : t≤k

namespace Model
variable (M : Model V t k m)
abbrev Word := M.master → Equiv.Perm (Fin m)

def table (j : M.master) (g : Equiv.Perm (Fin m)) :=
  transport (g.toEmbedding.trans (carrierEmbedding j.val (M.design.1 _ j.property))) M.pattern

theorem table_local (j : M.master) (g : Equiv.Perm (Fin m)) : Local j.val (M.table j g) t k :=
  local_relabelling _ _ _ M.inner

@[simp] theorem table_card (j : M.master) (g : Equiv.Perm (Fin m)) :
    (M.table j g).card=M.pattern.card := card_transport ..

variable [DecidableEq V]

def layers (w : M.Word) (P : Finset V) : Finset (Finset V) :=
  if h : P∈M.master then M.table ⟨P,h⟩ (w ⟨P,h⟩) else ∅

def blocks (w : M.Word) := refineBlocks M.master (M.layers w)

theorem layers_local (w : M.Word) {P : Finset V} (h : P∈M.master) : Local P (M.layers w P) t k := by
  simpa only [layers,dif_pos h] using M.table_local ⟨P,h⟩ (w ⟨P,h⟩)

theorem ordinary (w : M.Word) : (M.blocks w).IsBlockDesign t k :=
  refine_isBlockDesign M.design _ (fun _ hp => M.layers_local w hp)

theorem size (w : M.Word) : (M.blocks w).card=M.master.card*M.pattern.card :=
  refine_card M.design M.order _ (fun _ hp => M.layers_local w hp)
     (fun _ hp => by simp only [layers,dif_pos hp,table_card])

theorem common_blocks (w : M.Word) (T : Finset (Finset V)) :
    (M.blocks w ∩ T).card=∑ j : M.master,(M.table j (w j) ∩ T).card := by
  rw [blocks,refineBlocks,biUnion_inter,card_biUnion]
  · calc _ = ∑ j : M.master,(M.layers w j.val ∩ T).card := (sum_attach _ _).symm
         _ = _ := sum_congr rfl fun j _ => by simp only [layers,dif_pos j.property]
  · intro P hp Q hq ne
    apply (disjoint_options M.design M.order hp hq ne).mono
    · exact fun C hc => mem_powersetCard.mpr ((M.layers_local w hp).1 C (mem_inter.mp hc).1)
    · exact fun C hc => mem_powersetCard.mpr ((M.layers_local w hq).1 C (mem_inter.mp hc).1)

#print axioms ordinary
#print axioms common_blocks
end Model
end
end Erdos722.BlockRefinements
