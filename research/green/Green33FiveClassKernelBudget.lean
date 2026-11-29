import Green33KernelFiberFamilies

/-! At quotient order five, bases supported on three consecutive labels
reduce to a kernel basis and one additive complement of that basis. -/
namespace Green33MixedKernel
open Finset Green33ForcedLift Green33DiagonalLift
open scoped Pointwise

def fiveLabels : Finset (ZMod 5) := {0,1,2}

private theorem forced_rows : forced fiveLabels 0 0 ∧ forced fiveLabels 2 2 ∧
    forced fiveLabels 0 1 ∧ forced fiveLabels 2 1 := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro a ha b hb hab
  all_goals
    simp only [fiveLabels,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> revert hab <;> decide +kernel

private theorem five_univ : (univ : Finset (ZMod 5)) = {0,1,2,3,4} := by decide +kernel
private theorem different : (0:ZMod 5)≠1 ∧ (0:ZMod 5)≠2 ∧ (0:ZMod 5)≠3 ∧
    (0:ZMod 5)≠4 ∧ (1:ZMod 5)≠2 ∧ (1:ZMod 5)≠3 ∧ (1:ZMod 5)≠4 ∧
    (2:ZMod 5)≠3 ∧ (2:ZMod 5)≠4 ∧ (3:ZMod 5)≠4 := by decide +kernel

open scoped Classical
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
theorem five_kernel_budget (π : G →+ ZMod 5) (onto : Function.Surjective π) (k : ℕ) :
    (∃ A : Finset G, A+A=univ ∧ (∀ a∈A, π a∈fiveLabels) ∧ A.card ≤ k) ↔
      ∃ B C : Finset π.ker, B+B=univ ∧ B+C=univ ∧ 2*B.card+C.card ≤ k := by
  classical
  obtain ⟨h01,h02,h03,h04,h12,h13,h14,h23,h24,h34⟩ := different
  constructor
  · rintro ⟨A,full,support,cap⟩
    choose rep sectionEq using onto
    let X (i : ZMod 5) := Green33DiagonalLift.slice π A (rep i)
    have row (i j : ZMod 5) (only : forced fiveLabels i j) : X i+X j=univ := by
      apply forced_mixed_covers π A fiveLabels (rep i) (rep j) full support
      simpa only [sectionEq] using only
    have card (i : ZMod 5) : (X i).card=(part π A i).card := by
      simp only [X,slice_card,sectionEq]
    have small : (X 0).card+(X 1).card+(X 2).card ≤ k := by
      have sub := sum_le_sum_of_subset (f:=fun i=>(part π A i).card) (subset_univ fiveLabels)
      rw [part_sum] at sub
      simp [fiveLabels,h01,h02,h12] at sub
      rw [card,card,card]
      omega
    obtain ⟨f00,f22,f01,f21⟩ := forced_rows
    by_cases low : (X 0).card ≤ (X 2).card
    · exact ⟨X 0,X 1,row 0 0 f00,row 0 1 f01,by omega⟩
    · exact ⟨X 2,X 1,row 2 2 f22,row 2 1 f21,by omega⟩
  · rintro ⟨B,C,BB,BC,cap⟩
    let F (i : ZMod 5) := if i=1 then C else if i=0 ∨ i=2 then B else ∅
    have f0 : F 0=B := by simp [F,h01]
    have f1 : F 1=C := by simp [F]
    have f2 : F 2=B := by simp [F,Ne.symm h12]
    have f3 : F 3=∅ := by simp [F,Ne.symm h13,Ne.symm h03,Ne.symm h23]
    have f4 : F 4=∅ := by simp [F,Ne.symm h14,Ne.symm h04,Ne.symm h24]
    have covers (z : ZMod 5) : ∃ i j, i+j=z ∧ F i+F j=univ := by
      have cases : ∀ z : ZMod 5, z=0 ∨ z=1 ∨ z=2 ∨ z=3 ∨ z=4 := by decide +kernel
      rcases cases z with e|e|e|e|e <;> subst z
      · exact ⟨0,0,by decide,by simpa only [f0] using BB⟩
      · exact ⟨0,1,by decide,by simpa only [f0,f1] using BC⟩
      · exact ⟨0,2,by decide,by simpa only [f0,f2] using BB⟩
      · exact ⟨2,1,by decide,by simpa only [f2,f1] using BC⟩
      · exact ⟨2,2,by decide,by simpa only [f2] using BB⟩
    obtain ⟨A,full,support,card⟩ := assemble_family π onto F covers
    refine ⟨A,full,?_,?_⟩
    · intro a ha
      by_contra no
      have ne : π a ≠ 0 ∧ π a ≠ 1 ∧ π a ≠ 2 := by simpa [fiveLabels] using no
      have empty : F (π a)=∅ := by simp [F,ne.1,ne.2.1,ne.2.2]
      simpa [empty] using support a ha
    · rw [card,five_univ]
      simp [h01,h02,h03,h04,h12,h13,h14,h23,h24,h34,f0,f1,f2,f3,f4]
      omega

#print axioms five_kernel_budget
end Green33MixedKernel
