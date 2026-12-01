import Green51AllowedLineMoves
import Green51PrunedTranslationWitness

/-! # Preserving an individual line target after deleting forbidden endpoints -/

open scoped Pointwise

open Finset
open scoped Classical Pointwise

namespace Green51SharedLines

variable {Q K : Type*} [AddCommGroup Q] [DecidableEq Q] [Fintype Q]
    [Field K] [DecidableEq K] [Fintype K] [CharP K 2]

noncomputable def leftLabel {A B : Finset K} (full : A+B=univ) (j : Q) (x : K)
    (m : Kˣ × (Q → K)) : Q × K := (0,leftValue full m.1 (m.2 j) x)

noncomputable def rightLabel {A B : Finset K} (full : A+B=univ) (j : Q) (x : K)
    (m : Kˣ × (Q → K)) : Q × K := (j,x-leftValue full m.1 (m.2 j) x)

theorem rooted_cover {A B : Finset K} (full : A+B=univ) {Y : Finset Q}
    (D T : Finset (Q × K)) (two : ∀ h : Q,h+h=0) (safe : ∀ d ∈ D,d.1≠0)
    {j : Q} (hj : j ∈ Y) (x : K) (m : Kˣ × (Q → K)) (g : Q × K)
    (clean : m ∉ forbiddenMoves full D j x)
    (room : g ∉ externalMoves D T (leftLabel full j x m) (rightLabel full j x m)) :
    let P := rowBank Y A B (m.1 : K) m.2
    (j,x) ∈ extend D T P g+extend D T P g := by
  let u := leftValue full m.1 (m.2 j) x
  let v := x-u
  have pair : u+v=x := by dsimp [v];abel
  have low : (0,u) ∈ rowBank Y A B (m.1 : K) m.2 := mem_bank.mpr (Or.inl ⟨rfl,left_data ..⟩)
  have high : (j,v) ∈ rowBank Y A B (m.1 : K) m.2 := mem_bank.mpr (Or.inr ⟨hj,right_data ..⟩)
  have no := clear_coordinates full Y D two safe j x m clean
  have lowClean : ∀ y ∈ rowBank Y A B (m.1 : K) m.2,(0,u)+y ∉ D := by
    rintro ⟨h,y⟩ hy bad
    have excl := (no ((0,u)+(h,y)) bad).1
    apply excl
    change (0+h,u+(u+y)) ∈ _
    rwa [zero_add,←add_assoc,CharTwo.add_self_eq_zero,zero_add]
  have highClean : ∀ y ∈ rowBank Y A B (m.1 : K) m.2,(j,v)+y ∉ D := by
    rintro ⟨h,y⟩ hy bad
    have excl := (no ((j,v)+(h,y)) bad).2
    apply excl
    change (j+(j+h),v+(v+y)) ∈ _
    rwa [←add_assoc,two,zero_add,←add_assoc,CharTwo.add_self_eq_zero,zero_add]
  have ht (y : Q × K) : y+y=0 := Prod.ext (two _) (CharTwo.add_self_eq_zero _)
  have out := keep_witness ht D T _ low high lowClean highClean room
  have eq : ((0,u) : Q × K)+(j,v)=(j,x) := Prod.ext (zero_add _) pair
  exact eq ▸ out

theorem pick_few {P Z : Type*} [Fintype P] [DecidableEq P] [Nonempty P] [DecidableEq Z]
    (U : Finset Z) (bad : Z → Finset P) {k : ℕ} (kp : 0 < k)
    (cap : ∀ z ∈ U,(bad z).card*k ≤ Fintype.card P) :
    ∃ p : P,(U.filter fun z => p ∈ bad z).card*k ≤ U.card := by
  classical
  have b : ∀ z ∈ U,(bad z).card ≤ Fintype.card P/k := fun z hz => (Nat.le_div_iff_mul_le kp).mpr (cap z hz)
  obtain ⟨p,hp⟩ := Green51RepeatedAxes.choose_light U bad (Fintype.card P/k) b
  refine ⟨p,?_⟩
  let n := (U.filter fun z => p ∈ bad z).card
  have scaled : n*k*Fintype.card P ≤ U.card*Fintype.card P := by
    calc _ = (n*Fintype.card P)*k := by ring
         _ ≤ ((Fintype.card P/k)*U.card)*k := Nat.mul_le_mul_right _ hp
         _ = U.card*((Fintype.card P/k)*k) := by ring
         _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  exact Nat.le_of_mul_le_mul_right scaled Fintype.card_pos

end Green51SharedLines

#print axioms Green51SharedLines.rooted_cover
#print axioms Green51SharedLines.pick_few
