import Green33RobustCyclicLift
import Green33ApproximateCovers

/-! A parity obstruction to lifting strict double covers across a two-element kernel. -/
open Finset
open scoped Pointwise
namespace Green33TwoSheetTrades
variable {H C : Type*} [AddCommGroup H] [Fintype H] [AddCommGroup C] [DecidableEq C]
/-- Three equal projected differences only have two possible lifted
differences. One of the three crossed pair sums must coincide. -/
theorem crossing_triangle (π : H →+ C) (degree : Fintype.card π.ker=2)
    (s : C → H) (right : Function.RightInverse s π) (d x y z : C) :
    s (x+d)+s y=s x+s (y+d) ∨ s (x+d)+s z=s x+s (z+d) ∨ s (y+d)+s z=s y+s (z+d) := by
  classical
  let bit (i : C) : π.ker := ⟨s (i+d)-s i-s d,by simp only [AddMonoidHom.mem_ker,map_sub,right _]; abel⟩
  have hit (i j : C) (eq : bit i=bit j) : s (i+d)+s j=s i+s (j+d) := by
    have e := congrArg (fun k : π.ker => (k : H)) eq
    change s (i+d)-s i-s d=s (j+d)-s j-s d at e
    linear_combination (norm := abel) e
  by_cases xy : bit x=bit y
  · exact Or.inl (hit x y xy)
  by_cases xz : bit x=bit z
  · exact Or.inr (Or.inl (hit x z xz))
  by_cases yz : bit y=bit z
  · exact Or.inr (Or.inr (hit y z yz))
  have bound := card_le_univ ({bit x,bit y,bit z} : Finset π.ker)
  rw [degree] at bound
  simp [xy,xz,yz] at bound
#print axioms crossing_triangle
/-- These four orderings exhaust all ordinary label pairs in the specified row. -/
def onlyCrossings (B : Finset C) (d x y : C) : Prop :=
  ∀ i ∈ B, ∀ j ∈ B, i+j=(x+d)+y →
    (i=x+d ∧ j=y) ∨ (i=y ∧ j=x+d) ∨ (i=x ∧ j=y+d) ∨ (i=y+d ∧ j=x)

variable [DecidableEq H]

omit [Fintype H] [DecidableEq C] in
private theorem miss_crossing (π : H →+ C) (s : C → H) (right : Function.RightInverse s π)
    (B : Finset C) (d x y : C) (only : onlyCrossings B d x y)
    (collide : s (x+d)+s y=s x+s (y+d)) (t : π.ker) (nz : t≠0) :
    (s (x+d)+s y)+(t : H) ∉ B.image s + B.image s := by
  intro hit
  obtain ⟨_,hi,_,hj,eq⟩ := mem_add.mp hit
  obtain ⟨i,ib,rfl⟩ := mem_image.mp hi
  obtain ⟨j,jb,rfl⟩ := mem_image.mp hj
  have row := congrArg π eq
  simp only [map_add,right _,AddMonoidHom.mem_ker.mp t.property,add_zero] at row
  have same : s i+s j=s (x+d)+s y := by
    rcases only i ib j jb row with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact add_comm _ _
    · exact collide.symm
    · exact (add_comm ..).trans collide.symm
  apply nz
  apply Subtype.ext
  change (t : H)=0
  rw [same] at eq
  linear_combination (norm := abel) -eq

def triangleRows (d x y z : C) : Finset C := {(x+d)+y,(x+d)+z,(y+d)+z}

/-- A rigid triangle forces a physical hole in one of its three rows. -/
theorem triangle_hole (π : H →+ C) (degree : Fintype.card π.ker=2)
    (s : C → H) (right : Function.RightInverse s π) (B : Finset C) (d x y z : C)
    (xy : onlyCrossings B d x y) (xz : onlyCrossings B d x z) (yz : onlyCrossings B d y z) :
    ∃ h ∈ (B.image s+B.image s)ᶜ, π h∈triangleRows d x y z := by
  have : Nontrivial π.ker := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨t,nz⟩ := exists_ne (0 : π.ker)
  have fail (a b : C) (o : onlyCrossings B d a b) (e : s (a+d)+s b=s a+s (b+d))
      (row : (a+d)+b∈triangleRows d x y z) : ∃ h ∈ (B.image s+B.image s)ᶜ, π h∈triangleRows d x y z := by
    refine ⟨_,mem_compl.mpr (miss_crossing π s right B d a b o e t nz),?_⟩
    simpa only [map_add,right _,AddMonoidHom.mem_ker.mp t.property,add_zero] using row
  rcases crossing_triangle π degree s right d x y z with h|h|h
  · exact fail _ _ xy h (by simp [triangleRows])
  · exact fail _ _ xz h (by simp [triangleRows])
  · exact fail _ _ yz h (by simp [triangleRows])

/-- Triangles with pairwise disjoint quotient row sets force distinct
ordinary holes, even when they use common input labels. -/
theorem triangle_packing {I : Type*} [Fintype I] (π : H →+ C) (degree : Fintype.card π.ker=2)
    (s : C → H) (right : Function.RightInverse s π) (B : Finset C) (d x y z : I → C)
    (xy : ∀ i, onlyCrossings B (d i) (x i) (y i)) (xz : ∀ i, onlyCrossings B (d i) (x i) (z i))
    (yz : ∀ i, onlyCrossings B (d i) (y i) (z i))
    (disj : Pairwise fun i j => Disjoint (triangleRows (d i) (x i) (y i) (z i)) (triangleRows (d j) (x j) (y j) (z j))) :
    Fintype.card I ≤ (B.image s+B.image s)ᶜ.card := by
  classical
  choose hole miss row using fun i => triangle_hole π degree s right B (d i) (x i) (y i) (z i) (xy i) (xz i) (yz i)
  rw [←card_univ]
  apply card_le_card_of_injOn hole (fun i _ => miss i)
  intro i _ j _ eq
  by_contra ne
  exact (disjoint_left.mp (disj ne)) (row i) (eq.symm ▸ row j)

/-- Three rigid crossed rows obstruct every section lift to a basis.
The statement includes ordinary diagonal sums in the row hypotheses. -/
theorem triangle_no_cover (π : H →+ C) (degree : Fintype.card π.ker=2)
    (s : C → H) (right : Function.RightInverse s π) (B : Finset C) (d x y z : C)
    (xy : onlyCrossings B d x y) (xz : onlyCrossings B d x z) (yz : onlyCrossings B d y z) :
    B.image s+B.image s ≠ univ := by
  obtain ⟨h,miss,_⟩ := triangle_hole π degree s right B d x y z xy xz yz
  intro full
  simp [full] at miss
#print axioms triangle_hole
#print axioms triangle_packing
#print axioms triangle_no_cover

/-- A strict double cover modulo sixteen with an inconsistent triangle
on the odd rows 5, 11 and 13. -/
def exampleSeed : Finset (ZMod 16) := {0,1,2,3,4,6,9,10,14}

theorem example_double : ∀ c : ZMod 16,
    2 ≤ ((exampleSeed.powersetCard 2).filter fun p => Green33ApproximateCovers.pairSum p=c).card := by
  decide +kernel

theorem example_no_cover
    (s : ZMod (16 : ℕ+) → ZMod ((16 : ℕ+)*(2 : ℕ+)).val)
    (right : Function.RightInverse s (Green33RobustLifts.projection 16 2)) :
    exampleSeed.image s+exampleSeed.image s≠univ := by
  apply triangle_no_cover _ (Green33RobustLifts.kernel_order 16 2) s right exampleSeed 1 1 3 9
  · exact (show onlyCrossings (C:=ZMod 16) exampleSeed 1 1 3 from by unfold onlyCrossings; decide +kernel)
  · exact (show onlyCrossings (C:=ZMod 16) exampleSeed 1 1 9 from by unfold onlyCrossings; decide +kernel)
  · exact (show onlyCrossings (C:=ZMod 16) exampleSeed 1 3 9 from by unfold onlyCrossings; decide +kernel)
#print axioms example_double
#print axioms example_no_cover
end Green33TwoSheetTrades
