import Erdos722CriticalAdjacencyLinks
import Mathlib.Order.Preorder.Finite

/-! Greedy maximal extension gives positive packing density at every order. -/
namespace Erdos722.CriticalOrbitPacking
open Finset CriticalDirections
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

def packing (r k : ℕ) (D : Finset (Finset X)) : Prop :=
  (∀ A∈D,A.card=k) ∧ ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r

theorem dense_extension {r k : ℕ} (rk : r≤k) (fit : k≤Fintype.card X)
    {D : Finset (Finset X)} (hD : packing r k D) :
    ∃ E : Finset (Finset X),D⊆E ∧ packing r k E ∧
      (Fintype.card X).choose r≤E.card*(k.choose r)^2 := by
  obtain ⟨E,sub,maximal⟩ := Finite.exists_le_maximal (p:=packing r k) hD
  have good := maximal.1
  have covered (U : Finset X) (size : U.card=k) : ∃ A∈E,r≤(U∩A).card := by
    by_contra! miss
    have more : packing r k (insert U E) := by
      constructor
      · intro A ha
        rcases mem_insert.mp ha with rfl|ha
        · exact size
        · exact good.1 A ha
      · intro A ha B hb ne
        rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hb with rfl|hb
        · exact (ne rfl).elim
        · exact miss B hb
        · rw [inter_comm];exact miss A ((mem_insert.mp ha).resolve_left ne)
        · exact good.2 A ha B hb ne
    have old : U∈E := maximal.2 more (subset_insert ..) (mem_insert_self ..)
    have impossible := miss U old
    rw [inter_self,size] at impossible
    omega
  let N := fun A : Finset X => (A.powersetCard r).biUnion (supersets k)
  have cover : ksets k ⊆ E.biUnion N := by
    intro U hu
    obtain ⟨A,hA,fitU⟩ := covered U (mem_powersetCard.mp hu).2
    obtain ⟨T,subT,sz⟩ := exists_subset_card_eq fitU
    exact mem_biUnion.mpr ⟨A,hA,mem_biUnion.mpr ⟨T,
      mem_powersetCard.mpr ⟨subT.trans inter_subset_right,sz⟩,
      mem_filter.mpr ⟨hu,subT.trans inter_subset_left⟩⟩⟩
  let v := Fintype.card X
  have count (A : Finset X) (hA : A∈E) : (N A).card≤k.choose r*(v-r).choose (k-r) := by
    have b : (N A).card≤(A.powersetCard r).card*(v-r).choose (k-r) := by
      apply list_card
      intro T hT
      have sz := (mem_powersetCard.mp hT).2
      rw [supersets_count T (sz.trans_le rk),sz]
    simpa [good.1 A hA] using b
  have total : v.choose k ≤ E.card*(k.choose r*(v-r).choose (k-r)) := by
    simpa [ksets,v] using (card_le_card cover).trans (list_card E N _ count)
  have m := Nat.mul_le_mul_right (k.choose r) total
  rw [Nat.choose_mul rk] at m
  have b : v.choose r*(v-r).choose (k-r)≤(E.card*(k.choose r)^2)*(v-r).choose (k-r) := by
    simpa only [pow_two,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using m
  exact ⟨E,sub,good,Nat.le_of_mul_le_mul_right b (Nat.choose_pos (by dsimp [v];omega))⟩

#print axioms packing
#print axioms dense_extension
end
end Erdos722.CriticalOrbitPacking
