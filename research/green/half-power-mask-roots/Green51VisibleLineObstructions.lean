import Green51BatchedSlopeRepairs

/-! # Which forbidden sums can meet a witness on a selected line -/

open scoped Pointwise

open Finset
open scoped Classical Pointwise

namespace Green51SharedLines

variable {Q K : Type*} [AddCommGroup Q] [DecidableEq Q] [Fintype Q]
    [Field K] [DecidableEq K] [Fintype K] [CharP K 2]

def visible (D : Finset (Q × K)) (Y : Finset Q) (j : Q) : Finset (Q × K) :=
  D.filter fun d => d.1 ∈ Y ∨ j+d.1 ∈ Y

theorem visible_witness {A B : Finset K} (full : A+B=univ) (D T : Finset (Q × K))
    (two : ∀ v : Q, v+v=0) (safe : ∀ d ∈ D, d.1≠0) {Y : Finset Q} {j : Q}
    (hj : j ∈ Y) (x : K) (m : Kˣ × (Q → K)) (g : Q × K)
    (clean : m ∉ forbiddenMoves full (visible D Y j) j x)
    (room : g ∉ externalMoves D T (leftLabel full j x m) (rightLabel full j x m)) :
    let P := rowBank Y A B (m.1 : K) m.2
    (j,x) ∈ extend D T P g + extend D T P g := by
  classical
  let u := leftValue full m.1 (m.2 j) x
  let v := x-u
  let P := rowBank Y A B (m.1 : K) m.2
  have low : (0,u) ∈ P := mem_bank.mpr (Or.inl ⟨rfl,left_data ..⟩)
  have high : (j,v) ∈ P := mem_bank.mpr (Or.inr ⟨hj,right_data ..⟩)
  have no := clear_coordinates full Y (visible D Y j) two
    (fun d hd => safe d (mem_filter.mp hd).1) j x m clean
  have lowClean : ∀ y ∈ P,(0,u)+y ∉ D := by
    rintro ⟨h,y⟩ hy bad
    have row : h ∈ Y := (mem_bank.mp hy).resolve_left (fun zero =>
      safe _ bad ((zero_add h).trans zero.1)) |>.1
    have hit := (no ((0,u)+(h,y)) (mem_filter.mpr ⟨bad,Or.inl (by simpa using row)⟩)).1
    apply hit
    change (0+h,u+(u+y)) ∈ P
    rwa [zero_add,←add_assoc,CharTwo.add_self_eq_zero,zero_add]
  have highClean : ∀ y ∈ P,(j,v)+y ∉ D := by
    rintro ⟨h,y⟩ hy bad
    have cond : j+h ∈ Y ∨ j+(j+h) ∈ Y := by
      rcases mem_bank.mp hy with ⟨rfl,_⟩|⟨member,_⟩
      · exact Or.inl (by simpa using hj)
      · exact Or.inr (by simpa [←add_assoc,two] using member)
    have hit := (no ((j,v)+(h,y)) (mem_filter.mpr ⟨bad,cond⟩)).2
    apply hit
    change (j+(j+h),v+(v+y)) ∈ P
    rwa [←add_assoc,two,zero_add,←add_assoc,CharTwo.add_self_eq_zero,zero_add]
  have ht (y : Q × K) : y+y=0 := Prod.ext (two _) (CharTwo.add_self_eq_zero _)
  have sum : ((0,u) : Q × K)+(j,v)=(j,x) := Prod.ext (zero_add _) (by dsimp [v];abel)
  exact sum ▸ keep_witness ht D T P low high lowClean highClean room

end Green51SharedLines

#print axioms Green51SharedLines.visible_witness
