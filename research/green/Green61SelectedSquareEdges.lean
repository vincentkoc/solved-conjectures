import Green61CommonNeighbourCounts

/-! # Choose one representation for every prescribed square -/

open Finset Green61CommonNeighbourCounts
open scoped Classical Pointwise

namespace Green61SelectedSquareEdges

theorem entries (A B : Finset ℕ) (T : Finset (ℕ × ℕ)) (sub : T ⊆ A ×ˢ B) :
    edges A B (fun a b => (a,b) ∈ T) = T.card := by
  have eq : ((A ×ˢ B).filter fun p => p ∈ T) = T := by
    ext p
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨sub h,h⟩⟩
  calc
    edges A B (fun a b => (a,b) ∈ T) = ∑ a ∈ A, ∑ b ∈ B, bit ((a,b) ∈ T) := by rw [edges]; unfold degree; rw [sum_comm]
    _ = ((A ×ˢ B).filter fun p => p ∈ T).card := by
      rw [card_filter,sum_product]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      by_cases h : (a,b) ∈ T <;> simp [bit,h]
    _ = T.card := congrArg card eq

theorem choose_edges (n : ℕ) (A B : Finset ℕ)
    (cover : (Icc 1 n).image (·^2) ⊆ A+B) :
    ∃ T : Finset (ℕ × ℕ), T ⊆ A ×ˢ B ∧ T.card = n ∧
      (∀ p ∈ T, ∃ j ∈ Icc 1 n, j^2 = p.1 + p.2) ∧
      Set.InjOn (fun p : ℕ × ℕ => p.1+p.2) (T : Set (ℕ × ℕ)) := by
  classical
  have exists_pair (j : ℕ) (hj : j ∈ Icc 1 n) :
      ∃ p ∈ A ×ˢ B, p.1+p.2 = j^2 := by
    obtain ⟨a,ha,b,hb,eq⟩ := Finset.mem_add.mp (cover (mem_image.mpr ⟨j,hj,rfl⟩))
    exact ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,eq⟩
  let f := fun j => if h : j ∈ Icc 1 n then (exists_pair j h).choose else (0,0)
  have spec j (hj : j ∈ Icc 1 n) : f j ∈ A ×ˢ B ∧ (f j).1+(f j).2 = j^2 := by
    simpa only [f,dif_pos hj] using (exists_pair j hj).choose_spec
  have inject : Set.InjOn f (Icc 1 n : Finset ℕ) := by
    intro i hi j hj eq
    have eq2 := (spec i hi).2.symm.trans ((congrArg (fun p : ℕ × ℕ => p.1+p.2) eq).trans (spec j hj).2)
    nlinarith
  refine ⟨(Icc 1 n).image f,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    exact (spec j hj).1
  · rw [card_image_of_injOn inject,Nat.card_Icc]
    omega
  · intro p hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    exact ⟨j,hj,(spec j hj).2.symm⟩
  · intro p hp q hq eq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
    have eq2 := (spec i hi).2.symm.trans (eq.trans (spec j hj).2)
    have h : i=j := by nlinarith
    rw [h]

#print axioms entries
#print axioms choose_edges

end Green61SelectedSquareEdges
