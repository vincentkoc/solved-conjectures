import Green29IntegerIntervalRoots

/-! Ordinary translates of centered integer boxes attain the corner packing bound. -/

namespace Green29ExactBoxCover

open Finset Green29IntegerIntervalRoots Green29CartesianRootCapacity
open scoped Pointwise

def ends (m : ℕ) : Finset (Multiplicative ℤ) :=
  {Multiplicative.ofAdd (-(m:ℤ)),Multiplicative.ofAdd (m:ℤ)}

theorem two_ends {m : ℕ} (hm : 0 < m) : (ends m).card=2 := by
  have different : Multiplicative.ofAdd (-(m:ℤ)) ≠ Multiplicative.ofAdd (m:ℤ) := by
    intro h; change -(m:ℤ)=(m:ℤ) at h; omega
  exact Finset.card_pair different

theorem approximate {m : ℕ} (hm : 0 < m) (d : ℕ) :
    IsApproximateSubgroup ((2:ℝ)^d) (cart d (block m) : Set (Fin d → Multiplicative ℤ)) := by
  classical
  refine ⟨?_,?_,cart d (ends m),?_,?_⟩
  · apply Fintype.mem_piFinset.mpr
    intro i
    apply mem_block.mpr
    change -(m:ℤ) ≤ 0 ∧ (0:ℤ) ≤ m
    omega
  · ext x
    change (x⁻¹ ∈ cart d (block m)) ↔ (x ∈ cart d (block m))
    change (x⁻¹ ∈ Fintype.piFinset _) ↔ (x ∈ Fintype.piFinset _)
    rw [Fintype.mem_piFinset,Fintype.mem_piFinset]
    constructor
    · intro h i
      have hi := mem_block.mp (h i)
      change -(m:ℤ) ≤ -((x i).toAdd) ∧ -((x i).toAdd) ≤ m at hi
      apply mem_block.mpr
      omega
    · intro h i
      have hi := mem_block.mp (h i)
      apply mem_block.mpr
      change -(m:ℤ) ≤ -((x i).toAdd) ∧ -((x i).toAdd) ≤ m
      omega
  · rw [card_cart,two_ends hm]; norm_num
  · intro x hx
    have mem : x ∈ cart d (block (m*2)) := by
      simpa only [←Finset.coe_pow,mem_coe,cart_pow,block_pow] using hx
    have coords := Fintype.mem_piFinset.mp mem
    let ctr (i : Fin d) : Multiplicative ℤ :=
      Multiplicative.ofAdd (if 0 ≤ (x i).toAdd then (m:ℤ) else -(m:ℤ))
    refine ⟨ctr,?_,fun i => (ctr i)⁻¹*x i,?_,?_⟩
    · apply Fintype.mem_piFinset.mpr
      intro i
      dsimp [ctr]
      split <;> simp [ends]
    · apply Fintype.mem_piFinset.mpr
      intro i
      obtain ⟨lo,hi⟩ := mem_block.mp (coords i)
      apply mem_block.mpr
      change -(m:ℤ) ≤ -(if 0 ≤ (x i).toAdd then (m:ℤ) else -(m:ℤ))+(x i).toAdd ∧
        -(if 0 ≤ (x i).toAdd then (m:ℤ) else -(m:ℤ))+(x i).toAdd ≤ m
      split <;> omega
    · ext i; change ctr i*((ctr i)⁻¹*x i)=x i; group

end Green29ExactBoxCover

#print axioms Green29ExactBoxCover.ends
#print axioms Green29ExactBoxCover.two_ends
#print axioms Green29ExactBoxCover.approximate
