import Erdos722PartialDesignLinkCounts

/-! Count ordered block pairs by their intersection sizes using the partial-design link bound. -/
namespace Erdos722.HigherRegularPacking
open Finset
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem rank_neighbor_count {r k j : ℕ} (D : Finset (Finset X)) (uniform : ∀ A∈D,A.card=k)
    (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) (jr : j≤r) {A : Finset X} (a : A∈D) :
    (D.filter (fun B => (B∩A).card=j)).card*(k-j).choose (r-j) ≤ k.choose j*(Fintype.card X-j).choose (r-j) := by
  have cover : D.filter (fun B => (B∩A).card=j) ⊆ (A.powersetCard j).biUnion (star D) := by
    intro B hb
    obtain ⟨b,num⟩ := mem_filter.mp hb
    exact mem_biUnion.mpr ⟨B∩A,mem_powersetCard.mpr ⟨inter_subset_right,num⟩,mem_filter.mpr ⟨b,inter_subset_left⟩⟩
  calc
    _ ≤ (∑ J∈A.powersetCard j,(star D J).card)*(k-j).choose (r-j) :=
      Nat.mul_le_mul_right _ ((card_le_card cover).trans card_biUnion_le)
    _ = ∑ J∈A.powersetCard j,(star D J).card*(k-j).choose (r-j) := sum_mul ..
    _ ≤ ∑ _J∈A.powersetCard j,(Fintype.card X-j).choose (r-j) :=
      sum_le_sum fun J hJ => star_rank_count D uniform thin J (mem_powersetCard.mp hJ).2 jr
    _ = _ := by simp [uniform A a]

def rankPairs (D : Finset (Finset X)) (j : ℕ) := (D ×ˢ D).filter fun e => (e.2∩e.1).card=j

theorem rank_pair_count {r k j : ℕ} (D : Finset (Finset X)) (uniform : ∀ A∈D,A.card=k)
    (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) (jr : j≤r) :
    (rankPairs D j).card*(k-j).choose (r-j) ≤ D.card*(k.choose j*(Fintype.card X-j).choose (r-j)) := by
  have rows : (rankPairs D j).card=∑ A∈D,(D.filter (fun B => (B∩A).card=j)).card := by
    simp only [rankPairs,card_filter,sum_product]
  rw [rows,sum_mul]
  calc
    _ ≤ ∑ _A∈D,k.choose j*(Fintype.card X-j).choose (r-j) :=
      sum_le_sum fun A ha => rank_neighbor_count D uniform thin jr ha
    _ = _ := by simp

theorem partial_block_count {r k : ℕ} (D : Finset (Finset X)) (uniform : ∀ A∈D,A.card=k)
    (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) : D.card*k.choose r≤(Fintype.card X).choose r := by
  have h := star_rank_count D uniform thin ∅ (j:=0) rfl (Nat.zero_le r)
  simpa [star] using h

#print axioms rank_neighbor_count
#print axioms rank_pair_count
#print axioms partial_block_count
end
end Erdos722.HigherRegularPacking
