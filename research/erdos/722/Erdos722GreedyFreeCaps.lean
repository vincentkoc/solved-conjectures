import Erdos722FiveFaceFlagCounts

/-! In a sufficiently large pair design a greedy set of prescribed size
meets every block in at most two points. Each old pair forbids one block. -/
namespace Erdos722.CyclicPacking
open Finset
open scoped Classical
noncomputable section

def PairCap {v : ℕ} (D : Finset (Finset (Fin v))) (C : Finset (Fin v)) : Prop :=
  ∀ B∈D,(B∩C).card≤2

theorem extend_pair_cap {v : ℕ} {D : Finset (Finset (Fin v))} (des : D.IsBlockDesign 2 5)
    {C : Finset (Fin v)} (cap : PairCap D C) (room : C.card+5*C.card.choose 2<v) :
    ∃ y∉C,PairCap D (insert y C) := by
  classical
  let T := C.powersetCard 2
  let block (S : T) := (des.2 S.val (mem_powersetCard.mp S.property).2).choose
  have spec (S : T) : block S∈D ∧ S.val⊆block S :=
    (des.2 S.val (mem_powersetCard.mp S.property).2).choose_spec.1
  let covered := T.attach.biUnion block
  have count : covered.card≤C.card.choose 2*5 := by
    calc
      _ ≤ ∑ S∈T.attach,(block S).card := card_biUnion_le
      _ = ∑ _S∈T.attach,5 := sum_congr rfl (fun S _ => des.1 _ (spec S).1)
      _ = _ := by simp [T]
  have small : (C∪covered).card<(univ : Finset (Fin v)).card := by
    rw [card_univ,Fintype.card_fin]
    exact (card_union_le ..).trans_lt (by omega)
  obtain ⟨y,_,fresh⟩ := exists_mem_notMem_of_card_lt_card small
  refine ⟨y,fun h => fresh (mem_union_left _ h),?_⟩
  intro B hB
  by_cases hy : y∈B
  · have thin : (B∩C).card≤1 := by
      by_contra! large
      obtain ⟨S,sub,size⟩ := exists_subset_card_eq (show 2≤(B∩C).card by omega)
      let s : T := ⟨S,mem_powersetCard.mpr ⟨sub.trans inter_subset_right,size⟩⟩
      have eq : B=block s := (des.2 S size).unique ⟨hB,sub.trans inter_subset_left⟩ (spec s)
      exact fresh (mem_union_right _ (mem_biUnion.mpr ⟨s,mem_attach _ _,eq ▸ hy⟩))
    have sub : B∩insert y C ⊆ insert y (B∩C) := by
      intro x hx
      obtain ⟨xb,xc⟩ := mem_inter.mp hx
      rcases mem_insert.mp xc with eq|old
      · exact mem_insert.mpr (Or.inl eq)
      · exact mem_insert_of_mem (mem_inter.mpr ⟨xb,old⟩)
    have bound := (card_le_card sub).trans (card_insert_le ..)
    omega
  · have sub : B∩insert y C ⊆ B∩C := by
      intro x hx
      obtain ⟨xb,xc⟩ := mem_inter.mp hx
      exact mem_inter.mpr ⟨xb,(mem_insert.mp xc).resolve_left (fun eq => hy (eq ▸ xb))⟩
    exact (card_le_card sub).trans (cap B hB)

theorem exists_pair_cap {v : ℕ} {D : Finset (Finset (Fin v))} (des : D.IsBlockDesign 2 5)
    (n : ℕ) (room : n+5*n.choose 2<v) : ∃ C : Finset (Fin v),C.card=n ∧ PairCap D C := by
  induction n with
  | zero => exact ⟨∅,card_empty,fun B _ => by simp⟩
  | succ n ih =>
    have mono := Nat.choose_le_choose 2 (Nat.le_succ n)
    change n.choose 2≤(n+1).choose 2 at mono
    have prev : n+5*n.choose 2<v := by omega
    obtain ⟨C,hC,cap⟩ := ih prev
    obtain ⟨y,out,next⟩ := extend_pair_cap des cap (by simpa only [hC] using prev)
    exact ⟨insert y C,by rw [card_insert_of_notMem out,hC],next⟩

#print axioms PairCap
#print axioms extend_pair_cap
#print axioms exists_pair_cap
end
end Erdos722.CyclicPacking
