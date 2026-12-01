import Green51VerticalOmissionCovers

/-! # Two covering sheets would give a permutation on every mixed translate -/

open scoped Pointwise

open Finset Green51FibreGraphs
open scoped Classical Pointwise

namespace Green51PunctureUnions

variable {X Y : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
variable [Fintype X] [Fintype Y] [DecidableEq Y]

theorem disjoint_sheets (f : F → X → Y) (all : hits f) (size : Fintype.card X=Fintype.card Y)
    {d : X} (nd : d ≠ 0) (x z : X) : f 0 x+f 0 (x+d) ≠ f 1 z+f 1 (z+d) := by
  classical
  intro eq
  let g (v : X×F) := f v.2 v.1
  let h : X×F := (d,0)
  let v := f 0 x+f 0 (x+d)
  let S := univ.filter (fun p : X×F => g p+g (p+h)=v)
  have nh : h ≠ 0 := fun e => nd (congrArg Prod.fst e)
  have onto (y : Y) : ∃ p : X×F,g p+g (p+h)=y := by
    obtain ⟨i,u,hu⟩ := all d nd y
    exact ⟨(u,i),by simpa [g,h] using hu⟩
  have tight : Fintype.card (X×F)=2*Fintype.card Y := by simp [F,size,mul_comm]
  have two : S.card=2 := Green51FibreBalance.paired_derivative g h nh onto tight v
  have a : (x,(0:F)) ∈ S := by simp [S,g,h,v]
  have b : (x+d,(0:F)) ∈ S := by
    simp [S,g,h,v,add_assoc,ZModModule.add_self,add_comm (f 0 (x+d))]
  have c : (z,(1:F)) ∈ S := by simpa [S,g,h,v] using eq.symm
  have dx : x ≠ x+d := fun e => nd (add_left_cancel ((add_zero x).trans e)).symm
  have inc : ({(x,(0:F)),(x+d,0),(z,1)} : Finset (X×F)) ⊆ S := by
    intro w hw;rcases (by simpa only [mem_insert,mem_singleton] using hw :
      w=(x,0) ∨ w=(x+d,0) ∨ w=(z,1)) with rfl|rfl|rfl
    · exact a
    · exact b
    · exact c
  have big := card_le_card inc
  simp [Finset.card_insert_of_notMem,dx,two] at big

theorem mixed_permutation (f : F → X → Y) (all : hits f) (size : Fintype.card X=Fintype.card Y)
    (h : X) : Function.Bijective (fun x => f 0 x+f 1 (x+h)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,size⟩
  intro x y eq
  by_contra distinct
  let d := x+y
  have nd : d ≠ 0 := fun z => distinct (add_right_cancel (z.trans (ZModModule.add_self y).symm))
  have xd : x+d=y := by dsimp [d];rw [←add_assoc,ZModModule.add_self,zero_add]
  have hd : x+h+d=y+h := by rw [add_right_comm,xd]
  apply disjoint_sheets f all size nd x (x+h)
  rw [xd,hd]
  change f 0 x+f 1 (x+h)=f 0 y+f 1 (y+h) at eq
  have cross := congrArg (fun u => u+(f 0 y+f 1 (x+h))) eq
  calc _ = (f 0 x+f 1 (x+h))+(f 0 y+f 1 (x+h)) := by
             rw [add_add_add_comm,ZModModule.add_self,add_zero]
       _ = _ := cross
       _ = _ := by rw [add_add_add_comm,ZModModule.add_self,zero_add,add_comm]

end Green51PunctureUnions

#print axioms Green51PunctureUnions.disjoint_sheets
#print axioms Green51PunctureUnions.mixed_permutation
