import Erdos722ExposedPartialBlockPairs

/-! Counts of supports of two distinct blocks, indexed by their intersection size. -/
namespace Erdos722.CriticalDirections
open Finset HigherRegularPacking OddRegularPoisson
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

def joinedRows (D₀ D : Finset (Finset X)) (t : ℕ) : Finset (Finset X) :=
  D₀.biUnion (fun A => (D.filter (fun B => (B∩A).card=t)).image (fun B => A∪B))

omit [Fintype X] in
theorem mem_joinedRows {D₀ D : Finset (Finset X)} {t : ℕ} {W : Finset X} :
    W ∈ joinedRows D₀ D t ↔ ∃ A ∈ D₀, ∃ B ∈ D, (B∩A).card=t ∧ A∪B=W := by
  simp [joinedRows, and_assoc]

omit [Fintype X] in
theorem joinedRows_uniform {D : Finset (Finset X)} {k t : ℕ} (u : ∀ A∈D,A.card=k)
    {W : Finset X} (h : W ∈ joinedRows D D t) : W.card=2*k-t := by
  obtain ⟨A,ha,B,hb,size,rfl⟩ := mem_joinedRows.mp h
  have eq := card_union_add_card_inter A B
  rw [inter_comm, size, u A ha,u B hb] at eq
  omega

theorem joinedRows_card {D₀ D : Finset (Finset X)} {k r t : ℕ} (sub : D₀⊆D)
    (u : ∀ A∈D,A.card=k) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) (rk : r≤k) :
    (joinedRows D₀ D t).card ≤ D₀.card*(2^k*(Fintype.card X)^(r-t)) := by
  calc
    _ ≤ ∑ A ∈ D₀, ((D.filter (fun B => (B∩A).card=t)).image (fun B => A∪B)).card :=
      card_biUnion_le
    _ ≤ ∑ _A ∈ D₀, 2^k*(Fintype.card X)^(r-t) := by
      apply sum_le_sum
      intro A ha
      have hh := exposed_block_count D u thin rk A t
      rw [u A (sub ha)] at hh
      exact card_image_le.trans (hh.trans (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow ..)))
    _ = _ := by simp

theorem packing_card {D : Finset (Finset X)} {k r : ℕ} (u : ∀ A∈D,A.card=k)
    (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) (rk : r≤k) :
    D.card ≤ (Fintype.card X)^r := by
  simpa using exposed_block_count D u thin rk ∅ 0

theorem packing_point_card {D : Finset (Finset X)} {k r : ℕ} (u : ∀ A∈D,A.card=k)
    (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) (rk : r≤k) (hr : 1≤r) (x : X) :
    (D.filter (fun A => x ∈ A)).card ≤ (Fintype.card X)^(r-1) := by
  have h := star_rank_count D u thin {x} (card_singleton x) hr
  have pos : 0 < (k-1).choose (r-1) := Nat.choose_pos (by omega)
  have b := (Nat.le_mul_of_pos_right _ pos).trans h
  simpa [HigherRegularPacking.star] using b.trans ((Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left (Nat.sub_le ..) _))

theorem joinedRows_point_card {D : Finset (Finset X)} {k r t : ℕ} (u : ∀ A∈D,A.card=k)
    (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) (rk : r≤k) (hr : 1≤r) (x : X) :
    ((joinedRows D D t).filter (fun W => x∈W)).card ≤
      (Fintype.card X)^(r-1)*(2^k*(Fintype.card X)^(r-t)) := by
  let D₀ := D.filter (fun A => x ∈ A)
  have sub : (joinedRows D D t).filter (fun W => x∈W) ⊆ joinedRows D₀ D t := by
    intro W h
    obtain ⟨hw,hx⟩ := mem_filter.mp h
    obtain ⟨A,ha,B,hb,sz,rfl⟩ := mem_joinedRows.mp hw
    rcases mem_union.mp hx with ax | bx
    · exact mem_joinedRows.mpr ⟨A,mem_filter.mpr ⟨ha,ax⟩,B,hb,sz,rfl⟩
    · exact mem_joinedRows.mpr ⟨B,mem_filter.mpr ⟨hb,bx⟩,A,ha,by rwa [inter_comm],union_comm ..⟩
  exact (card_le_card sub).trans ((joinedRows_card (filter_subset ..) u thin rk).trans
    (Nat.mul_le_mul_right _ (packing_point_card u thin rk hr x)))

#print axioms mem_joinedRows
#print axioms joinedRows_uniform
#print axioms joinedRows_card
#print axioms packing_card
#print axioms packing_point_card
#print axioms joinedRows_point_card
end
end Erdos722.CriticalDirections
