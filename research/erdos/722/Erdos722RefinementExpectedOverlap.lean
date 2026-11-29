import Erdos722UniformRefinementBlocks
import Erdos722RefinementBlockCounts

/-! # Expected overlap with a fixed Steiner target inside one master block -/
namespace Erdos722.BlockRefinements
open Finset
noncomputable section
variable {X V : Type*} [Fintype X] [DecidableEq X] [DecidableEq V]

def candidates (e : X ↪ V) (k : ℕ) (T : Finset (Finset V)) :=
  ((univ : Finset X).powersetCard k).filter fun C => C.map e ∈ T

theorem candidates_card_le (e : X ↪ V) {t k : ℕ} (tk : t≤k) {T : Finset (Finset V)}
    (target : T.IsBlockDesign t k) {D : Finset (Finset X)} (localDesign : D.IsBlockDesign t k) :
    (candidates e k T).card ≤ D.card := by
  let P := univ.map e
  have sub : transport e (candidates e k T) ⊆ T.filter (fun C => C⊆P) := by
    intro C h
    obtain ⟨B,hB,rfl⟩ := mem_transport.mp h
    exact mem_filter.mpr ⟨(mem_filter.mp hB).2,map_subset_map.mpr (subset_univ _)⟩
  have le := Nat.mul_le_mul_right (k.choose t) (card_le_card sub)
  rw [card_transport] at le
  have cap := target_capacity target P
  have total : P.card.choose t=D.card*k.choose t := by rw [design_size localDesign];simp [P]
  exact Nat.le_of_mul_le_mul_right ((le.trans cap).trans total.le) (Nat.choose_pos tk)

theorem transported_overlap (e : X ↪ V) (g : Equiv.Perm X) {D : Finset (Finset X)}
    {k : ℕ} (uni : ∀ C∈D,C.card=k) (T : Finset (Finset V)) :
    (transport (g.toEmbedding.trans e) D ∩ T).card =
       ∑ C∈candidates e k T,if C∈transport g.toEmbedding D then 1 else 0 := by
  let L := (candidates e k T).filter (fun C => C∈transport g.toEmbedding D)
  have eq : transport e L=transport (g.toEmbedding.trans e) D ∩ T := by
    ext C
    constructor
    · intro h
      obtain ⟨B,hB,rfl⟩ := mem_transport.mp h
      obtain ⟨cand,hg⟩ := mem_filter.mp hB
      obtain ⟨A,hA,rfl⟩ := mem_transport.mp hg
      exact mem_inter.mpr ⟨mem_transport.mpr ⟨A,hA,(map_map ..).symm⟩,(mem_filter.mp cand).2⟩
    · intro h
      obtain ⟨edge,hit⟩ := mem_inter.mp h
      obtain ⟨A,hA,rfl⟩ := mem_transport.mp edge
      refine mem_transport.mpr ⟨A.map g.toEmbedding,mem_filter.mpr ⟨?_,mem_transport.mpr ⟨A,hA,rfl⟩⟩,map_map ..⟩
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by rw [card_map,uni A hA]⟩,by simpa only [map_map] using hit⟩
  rw [←eq,card_transport,←sum_filter]
  simp [L]

theorem local_overlap_total (e : X ↪ V) {D : Finset (Finset X)} {k : ℕ}
    (uni : ∀ C∈D,C.card=k) (T : Finset (Finset V)) :
    (Fintype.card X).choose k * (∑ g : Equiv.Perm X,(transport (g.toEmbedding.trans e) D ∩ T).card) =
      (candidates e k T).card * (Fintype.card (Equiv.Perm X)*D.card) := by
  simp_rw [transported_overlap e _ uni T]
  rw [sum_comm,mul_sum]
  calc _ = ∑ _C∈candidates e k T,Fintype.card (Equiv.Perm X)*D.card := by
         apply sum_congr rfl
         intro C hC
         exact hit_fraction D (mem_powersetCard.mp (mem_filter.mp hC).1).2 uni
       _ = _ := by simp

theorem local_overlap_bound (e : X ↪ V) {D : Finset (Finset X)} {T : Finset (Finset V)}
    {t k : ℕ} (tk : t≤k) (localDesign : D.IsBlockDesign t k) (target : T.IsBlockDesign t k) :
    (Fintype.card X).choose k * (∑ g : Equiv.Perm X,(transport (g.toEmbedding.trans e) D ∩ T).card) ≤
      D.card * (Fintype.card (Equiv.Perm X)*D.card) := by
  rw [local_overlap_total e localDesign.1 T]
  exact Nat.mul_le_mul_right _ (candidates_card_le e tk target localDesign)

#print axioms local_overlap_total
#print axioms local_overlap_bound
end
end Erdos722.BlockRefinements
