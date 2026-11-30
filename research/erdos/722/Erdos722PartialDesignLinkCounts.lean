import Erdos722RegularDesignCounts

/-! Extension counts for a prescribed subset inside a partial Steiner family. -/
namespace Erdos722.HigherRegularPacking
open Finset
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

def star (D : Finset (Finset X)) (J : Finset X) := D.filter (J⊆·)

theorem star_rank_count {r k j : ℕ} (D : Finset (Finset X)) (uniform : ∀ A∈D,A.card=k)
    (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) (J : Finset X) (size : J.card=j) (jr : j≤r) :
    (star D J).card*(k-j).choose (r-j) ≤ (Fintype.card X-j).choose (r-j) := by
  let F (A : Finset X) := (A \ J).powersetCard (r-j)
  have apart : ((star D J) : Set (Finset X)).PairwiseDisjoint F := by
    intro A hA B hB ne
    obtain ⟨a,ja⟩ := mem_filter.mp hA
    obtain ⟨b,jb⟩ := mem_filter.mp hB
    apply disjoint_left.mpr
    intro U hu hv
    obtain ⟨ua,us⟩ := mem_powersetCard.mp hu
    obtain ⟨ub,_⟩ := mem_powersetCard.mp hv
    have dis : Disjoint U J := disjoint_left.mpr fun x hx => (mem_sdiff.mp (ua hx)).2
    have sub : U∪J⊆A∩B := union_subset (fun x hx => mem_inter.mpr
      ⟨(mem_sdiff.mp (ua hx)).1,(mem_sdiff.mp (ub hx)).1⟩) (fun x hx => mem_inter.mpr ⟨ja hx,jb hx⟩)
    have count := card_le_card sub
    rw [card_union_of_disjoint dis,us,size,Nat.sub_add_cancel jr] at count
    exact (thin A a B b ne).not_ge count
  have cover : (star D J).biUnion F⊆Jᶜ.powersetCard (r-j) := by
    intro U hU
    obtain ⟨A,_,h⟩ := mem_biUnion.mp hU
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr ⟨fun x hx => mem_compl.mpr (mem_sdiff.mp (sub hx)).2,sz⟩
  have count := card_le_card cover
  have weight (A : Finset X) (ha : A∈star D J) : (F A).card=(k-j).choose (r-j) := by
    obtain ⟨a,ja⟩ := mem_filter.mp ha
    dsimp only [F]
    rw [card_powersetCard,card_sdiff_of_subset ja,uniform A a,size]
  rw [card_biUnion apart,sum_congr rfl weight,sum_const,nsmul_eq_mul,Nat.cast_id,
    card_powersetCard,card_compl,size] at count
  exact count

#print axioms star_rank_count
end
end Erdos722.HigherRegularPacking
