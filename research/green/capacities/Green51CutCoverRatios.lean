import Green51ExactCutCapacities

/-! # The optimal fractional cut cover at every odd girth -/

namespace Green51CutCapacity
open Green51GirthFrame Green51SharedRow
open scoped Classical

theorem capacity_three (g:ℕ) : capacity g 3=3*g-2*(g/3) := by unfold capacity;omega

theorem capacity_ratio (g b:ℕ) : 3*capacity g b≤capacity g 3*b := by
  let t := g/3
  have le : 2*t≤3*g := by dsimp [t];omega
  have h := Nat.sub_add_cancel le
  have eq : (3*g-2*t)*b+2*(b*t)=3*(b*g) := by
    calc _ = ((3*g-2*t)+2*t)*b := by ring
         _ = _ := by rw [h];ring
  rw [capacity_three]
  change 3*(b*g-2*((b*t+2)/3))≤(3*g-2*t)*b
  omega

theorem extremal_fraction {g:ℕ} (low:3≤g) (odd:Odd g) : ∃ m a:ℕ,
    (directions m a).card=Green51Nullity.rank (directions m a)+4 ∧
    ShortestOddCircuit (directions m a) (witness m a) ∧ (witness m a).card=g ∧
    Feasible (directions m a) 3 (3*g-2*(g/3)) ∧
    ∀ b k,Feasible (directions m a) b k → 3*k≤(3*g-2*(g/3))*b := by
  obtain ⟨m,a,size,sh,card,iff⟩ := extremal low odd
  refine ⟨m,a,size,sh,card,(iff 3 _).mpr (capacity_three g).symm.le,fun b k yes => ?_⟩
  rw [←capacity_three]
  exact (Nat.mul_le_mul_left 3 ((iff b k).mp yes)).trans (capacity_ratio g b)
end Green51CutCapacity
#print axioms Green51CutCapacity.capacity_three
#print axioms Green51CutCapacity.capacity_ratio
#print axioms Green51CutCapacity.extremal_fraction
