import Green29FractionalTranslateCovers
import Green29CartesianRootCapacity

/-! Eighth-power root capacity on centered integer intervals and their powers. -/

namespace Green29IntegerIntervalRoots

open Finset Green29CartesianRootCapacity
open scoped Pointwise

/-- The centered integer interval, in multiplicative notation for the group operation. -/
def block (m : ℕ) : Finset (Multiplicative ℤ) := (Icc (-(m:ℤ)) (m:ℤ) : Finset ℤ)

theorem mem_block {m : ℕ} {x : Multiplicative ℤ} :
    x ∈ block m ↔ -(m:ℤ) ≤ x.toAdd ∧ x.toAdd ≤ m := by
  change x.toAdd ∈ (Icc (-(m:ℤ)) (m:ℤ) : Finset ℤ) ↔ _
  exact Finset.mem_Icc

theorem card_block (m : ℕ) : (block m).card=2*m+1 := by
  change (Icc (-(m:ℤ)) (m:ℤ) : Finset ℤ).card = _
  rw [Int.card_Icc]
  omega

theorem block_mul (m n : ℕ) : block m * block n = block (m+n) := by
  ext x
  constructor
  · rintro hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hx
    obtain ⟨la,ua⟩ := mem_block.mp ha
    obtain ⟨lb,ub⟩ := mem_block.mp hb
    rw [mem_block]
    change _ ≤ a.toAdd+b.toAdd ∧ a.toAdd+b.toAdd ≤ _
    constructor <;> omega
  · intro hx
    obtain ⟨lo,hi⟩ := mem_block.mp hx
    let t : ℤ := max (-(m:ℤ)) (min (m:ℤ) x.toAdd)
    apply mem_mul.mpr
    refine ⟨Multiplicative.ofAdd t,mem_block.mpr ?_,Multiplicative.ofAdd (x.toAdd-t),
      mem_block.mpr ?_,?_⟩
    · change _ ≤ t ∧ t ≤ _; dsimp [t]; omega
    · change _ ≤ x.toAdd-t ∧ x.toAdd-t ≤ _; dsimp [t]; omega
    · change t+(x.toAdd-t)=x.toAdd; omega

theorem block_pow (m d : ℕ) : block m ^ d = block (m*d) := by
  induction d with
  | zero =>
    simp only [pow_zero,Nat.mul_zero]
    ext x
    rw [Finset.mem_one,mem_block]
    change x.toAdd = 0 ↔ _; omega
  | succ d ih => rw [pow_succ,ih,block_mul,Nat.mul_succ]

theorem root_iff {S : Finset (Multiplicative ℤ)} {m : ℕ} :
    S^8 ⊆ block m ^ 4 ↔ S ⊆ block (m/2) := by
  constructor
  · intro h x hx
    have powed := h (pow_mem_pow hx (n := 8))
    rw [block_pow,mem_block,Int.toAdd_pow] at powed
    rw [mem_block]; omega
  · intro h
    have powed : S^8 ⊆ block (m/2)^8 := Finset.pow_subset_pow_left h
    rw [block_pow]
    rw [block_pow] at powed
    exact powed.trans (fun x hx => mem_block.mpr (by
      obtain ⟨lo,hi⟩ := mem_block.mp hx
      constructor <;> omega))

theorem capacity_interval (m : ℕ) : capacity (block m)=2*(m/2)+1 := by
  obtain ⟨S,sz,root⟩ := attained (block m)
  apply le_antisymm
  · rw [←sz,←card_block]
    exact card_le_card (root_iff.mp root)
  · rw [←card_block]
    exact maximal (root_iff.mpr (Subset.rfl : block (m/2) ⊆ block (m/2)))

theorem box_capacity (m d : ℕ) : capacity (cart d (block m))=(2*(m/2)+1)^d := by
  rw [capacity_cart,capacity_interval]

end Green29IntegerIntervalRoots

#print axioms Green29IntegerIntervalRoots.block
#print axioms Green29IntegerIntervalRoots.mem_block
#print axioms Green29IntegerIntervalRoots.card_block
#print axioms Green29IntegerIntervalRoots.block_mul
#print axioms Green29IntegerIntervalRoots.block_pow
#print axioms Green29IntegerIntervalRoots.root_iff
#print axioms Green29IntegerIntervalRoots.capacity_interval
#print axioms Green29IntegerIntervalRoots.box_capacity
