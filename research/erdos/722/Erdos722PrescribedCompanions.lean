import Erdos722SimultaneousIntersectionAssembly

/-! Lift compatible relabellings of one marked local block to independent
prescriptions for several systems on the same master points. -/
namespace Erdos722.BlockRefinements
open Finset
noncomputable section

def markedBlock {α : Type*} (b : α) (keep : Bool) : Finset α := if keep then {b} else ∅

def HasCompanions {m : ℕ} (F : Finset (Finset (Fin m))) (I : Type*) : Prop :=
  ∀ B∈F, ∀ take : I → Bool, ∃ g : I → Equiv.Perm (Fin m),
    (∀ i, F ∩ F.map (g i).finsetCongr.toEmbedding = markedBlock B (take i)) ∧
    ∀ i j, i≠j → F.map (g i).finsetCongr.toEmbedding ∩ F.map (g j).finsetCongr.toEmbedding =
      markedBlock B (take i && take j)

private theorem thin_slice {α : Type*} [DecidableEq α] {T P : Finset α} {c : α} (hc : c∈T)
    (unique : ∀ x∈T∩P,x=c) {S : Finset α} (sub : S⊆P) :
    T∩S=markedBlock c (decide (c∈S)) := by
  by_cases mem : c∈S
  · simp only [mem,decide_true,markedBlock,if_true]
    ext x
    constructor
    · intro h
      exact mem_singleton.mpr (unique x (mem_inter.mpr ⟨(mem_inter.mp h).1,sub (mem_inter.mp h).2⟩))
    · intro h
      exact (mem_singleton.mp h) ▸ mem_inter.mpr ⟨hc,mem⟩
  · simp only [mem,decide_false,markedBlock,Bool.false_eq_true,if_false]
    apply eq_empty_iff_forall_notMem.mpr
    intro x h
    obtain ⟨hx,hs⟩ := mem_inter.mp h
    exact mem (unique x (mem_inter.mpr ⟨hx,sub hs⟩) ▸ hs)

private theorem map_marked {X V : Type*} (e : X ↪ V) (B : Finset X) (b : Bool) :
    transport e (markedBlock B b) = markedBlock (B.map e) b := by
  cases b <;> simp [markedBlock,transport,mapEmbedding_apply]

namespace Model
variable {V I : Type*} [DecidableEq V] {t k m : ℕ} (M : Model V t k m)

theorem prescribe_companions (u : M.Word) (P : Finset (Finset V)) (subP : P⊆M.blocks u)
    (thin : ∀ j,(M.table j (u j) ∩ P).card≤1) (S : I → Finset (Finset V))
    (sub : ∀ i,S i⊆P) (nonempty : M.pattern.Nonempty) (palette : HasCompanions M.pattern I) :
    ∃ w : I → M.Word, (∀ i,M.blocks u ∩ M.blocks (w i)=S i) ∧
      ∀ i j,i≠j → M.blocks (w i) ∩ M.blocks (w j)=S i ∩ S j := by
  classical
  have localize (j : M.master) : ∃ w : I → Equiv.Perm (Fin m),
      (∀ i,M.table j (u j) ∩ M.table j (w i) = M.table j (u j) ∩ S i) ∧
      ∀ i l,i≠l → M.table j (w i) ∩ M.table j (w l) = M.table j (u j) ∩ (S i ∩ S l) := by
    let e := (u j).toEmbedding.trans (carrierEmbedding j.val (M.design.1 _ j.property))
    let T := M.table j (u j)
    obtain ⟨B,hB,only⟩ : ∃ B∈M.pattern, ∀ C∈T∩P,C=B.map e := by
      by_cases some : (T∩P).Nonempty
      · obtain ⟨C,hC⟩ := some
        obtain ⟨B,hB,eq⟩ := mem_transport.mp (show C∈transport e M.pattern from (mem_inter.mp hC).1)
        exact ⟨B,hB,fun X hX => ((card_le_one_iff.mp (thin j)) hX hC).trans eq.symm⟩
      · obtain ⟨B,hB⟩ := nonempty
        exact ⟨B,hB,fun X hX => (some ⟨X,hX⟩).elim⟩
    have here : B.map e∈T := mem_transport.mpr ⟨B,hB,rfl⟩
    let take (i : I) : Bool := decide (B.map e∈S i)
    obtain ⟨g,anchor,pairs⟩ := palette B hB take
    refine ⟨fun i => (g i).trans (u j),?_,?_⟩
    · intro i
      rw [M.relative_table_inter,anchor,map_marked]
      exact (thin_slice here only (sub i)).symm
    · intro i l distinct
      rw [M.two_composed_tables,pairs i l distinct,map_marked]
      have slice := thin_slice here only (S:=S i ∩ S l) ((inter_subset_left).trans (sub i))
      simpa [take,mem_inter] using slice.symm
  choose v hv using localize
  let w (i : I) : M.Word := fun j => v j i
  exact ⟨w,fun i => M.assemble_intersection u (w i) u (S i) ((sub i).trans subP) (fun j => (hv j).1 i),
    fun i l ne => M.assemble_intersection (w i) (w l) u (S i∩S l)
      ((inter_subset_left.trans (sub i)).trans subP) (fun j => (hv j).2 i l ne)⟩

#print axioms prescribe_companions
end Model
end
end Erdos722.BlockRefinements
