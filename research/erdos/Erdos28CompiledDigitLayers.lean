import Erdos28DigitBlockEncoding
import Erdos28NonuniformBasisRepresentations

/-! Group consecutive digits of a nonuniform read-once machine into
blocks using the same state type. All digits are read least significant
first and each block has its prescribed length, including zero padding. -/

open Erdos28PaddedDigitRectangles Erdos28DigitBlockEncoding Erdos28LayeredStateRectangles
  Erdos28NonuniformBasisRepresentations

namespace Erdos28CompiledDigitLayers

variable {α Q : Type*}

def read (F : ℕ → Q → α → Q) (i : ℕ) (q : Q) : List α → Q
  | [] => q
  | a::u => read F (i+1) (F i q a) u

theorem read_append (F : ℕ → Q → α → Q) (u v : List α) (i : ℕ) (q : Q) :
    read F i q (u++v)=read F (i+u.length) (read F i q u) v := by
  induction u generalizing i q with
  | nil => simp [read]
  | cons a u ih => simpa [read,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using (ih (i+1) (F i q a))

variable {b l : ℕ} (F : ℕ → Q → Fin b → Q) (accept : Q → Prop)

def advance (off : ℕ) (q : Q) (a : Fin (b^l)) := read F (off*l) q (digits a)

def program (off : ℕ) (q : Q) (n : ℕ) : Program (b^l) n Q where
  start := q
  step i s a s' := advance F (off+i.val) s a=s'
  finish s a := accept (advance F (off+n) s a)

theorem run_tail (n off : ℕ) (q : Q) (σ : Fin (n+1) → Q)
    (x : Fin (n+2) → Fin (b^l)) :
    run (program (l:=l) F accept off q (n+1)) σ x ↔
      advance F off q (x 0)=σ 0 ∧
      run (program (l:=l) F accept (off+1) (σ 0) n) (fun i => σ i.succ) (fun i => x i.succ) := by
  have shift (i : Fin (n+1)) :
      before (program (l:=l) F accept off q (n+1)) σ i.succ =
        before (program (l:=l) F accept (off+1) (σ 0) n) (fun j => σ j.succ) i := by
    induction i using Fin.cases <;> rfl
  constructor
  · rintro ⟨h,fin⟩
    refine ⟨by simpa [program,before] using h 0,?_,?_⟩
    · intro i
      have hi := h i.succ
      change advance F (off+(i.val+1)) (before (program (l:=l) F accept off q (n+1)) σ i.castSucc.succ) (x i.castSucc.succ)=_ at hi
      rw [shift,show off+(i.val+1)=off+1+i.val by omega] at hi
      exact hi
    · change accept (advance F (off+(n+1)) (before (program (l:=l) F accept off q (n+1)) σ (Fin.last n).succ) _) at fin
      rw [shift,show off+(n+1)=off+1+n by omega] at fin
      exact fin
  · rintro ⟨first,rest,fin⟩
    constructor
    · intro i
      induction i using Fin.cases with
      | zero => simpa [program,before] using first
      | succ i =>
        change advance F (off+(i.val+1)) (before (program (l:=l) F accept off q (n+1)) σ i.castSucc.succ) (x i.castSucc.succ)=_
        rw [shift,show off+(i.val+1)=off+1+i.val by omega]
        exact rest i
    · change accept (advance F (off+(n+1)) (before (program (l:=l) F accept off q (n+1)) σ (Fin.last n).succ) _)
      rw [shift,show off+(n+1)=off+1+n by omega]
      exact fin

theorem program_correct (n : ℕ) (off : ℕ) (q : Q) (x : Fin (n+1) → Fin (b^l)) :
    (∃ σ,run (program (l:=l) F accept off q n) σ x) ↔ accept (read F (off*l) q (flatten x)) := by
  induction n generalizing off q with
  | zero =>
    have fl : flatten x=digits (x 0) := by simp [flatten,List.ofFn_succ]
    simp only [fl]
    constructor
    · rintro ⟨σ,h⟩
      exact h.2
    · intro h
      exact ⟨Fin.elim0,fun i => i.elim0,h⟩
  | succ n ih =>
    rw [flatten_cons,read_append,digits_length,show off*l+l=(off+1)*l by ring]
    constructor
    · rintro ⟨σ,h⟩
      obtain ⟨start,tail⟩ := (run_tail F accept n off q σ x).mp h
      apply (ih _ _ _).mp
      exact ⟨_,start.symm ▸ tail⟩
    · intro h
      obtain ⟨τ,ht⟩ := (ih _ _ _).mpr h
      let q' := advance F off q (x 0)
      refine ⟨Fin.cases q' τ,(run_tail F accept n off q _ x).mpr ⟨rfl,?_⟩⟩
      exact ht

end Erdos28CompiledDigitLayers
