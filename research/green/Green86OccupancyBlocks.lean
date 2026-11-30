import Green86OccupancyProduct

/-! A finite family of blocks can dominate the contribution from one hit
inside a parent, even if some of the blocks intersect each other. -/

namespace Green86OccupancyBlocks

open Finset Green86OccupancyProduct

variable {X ι : Type*} [DecidableEq X]

def adjacent (P : Finset X) (C : Finset (Finset X)) : Finset (Finset X) :=
  C.filter fun Q => (P ∩ Q).Nonempty

def hit (C : Finset (Finset X)) (x : X) : Prop := ∃ Q ∈ C, x ∈ Q

instance decidableHit (C : Finset (Finset X)) (x : X) : Decidable (hit C x) := by
  unfold hit; infer_instance

def weight (C : ι → Finset (Finset X)) (v : ℝ) (I : Finset ι) (x : X) : ℝ :=
  ∏ i ∈ I, (1 + if hit (C i) x then v else 0)

theorem weight_nonneg (C : ι → Finset (Finset X)) {v : ℝ} (hv : 0≤v) (I : Finset ι)
    (x : X) : 0 ≤ weight C v I x := by
  apply prod_nonneg
  intro i _
  split <;> linarith

theorem hit_sum (P : Finset X) (C : Finset (Finset X)) (f : X → ℝ) (hf : ∀ x, 0≤f x) :
    (∑ x ∈ P, if hit C x then f x else 0) ≤ ∑ Q ∈ adjacent P C, ∑ x ∈ Q, f x := by
  classical
  calc
    _ ≤ ∑ x ∈ P, ∑ Q ∈ adjacent P C, if x ∈ Q then f x else 0 := by
      apply sum_le_sum
      intro x hx
      split
      · rename_i h
        obtain ⟨Q,hQ,hxQ⟩ := h
        have mem : Q ∈ adjacent P C := mem_filter.mpr ⟨hQ,⟨x,mem_inter.mpr ⟨hx,hxQ⟩⟩⟩
        simpa [hxQ] using single_le_sum (f := fun R : Finset X => if x ∈ R then f x else 0)
          (fun R _ => by split <;> simp [hf]) mem
      · apply sum_nonneg; intro Q _; split <;> simp [hf]
    _ = ∑ Q ∈ adjacent P C, ∑ x ∈ P, if x ∈ Q then f x else 0 := sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro Q _
      rw [←sum_filter]
      apply sum_le_sum_of_subset_of_nonneg (fun x hx => (mem_filter.mp hx).2)
      exact fun x _ _ => hf x

end Green86OccupancyBlocks

#print axioms Green86OccupancyBlocks.adjacent
#print axioms Green86OccupancyBlocks.hit
#print axioms Green86OccupancyBlocks.decidableHit
#print axioms Green86OccupancyBlocks.weight
#print axioms Green86OccupancyBlocks.weight_nonneg
#print axioms Green86OccupancyBlocks.hit_sum
