import Green51FibreStages

/-! # Binary paths of nested quotient distributions -/

open Finset
open scoped Classical
namespace Green51FibreLaws

def bits (b : ℕ → Bool) : ℕ → ℕ
  | 0 => 1
  | i+1 => bits b i + (bits b i + (b i).toNat)

def width (b : ℕ → Bool) (i : ℕ) := bits b i+(b i).toNat

theorem bits_pos (b : ℕ → Bool) (i : ℕ) : 0 < bits b i := by
  induction i with
  | zero => exact Nat.zero_lt_one
  | succ i ih => simp only [bits];omega

theorem bits_grow (b : ℕ → Bool) : StrictMono (bits b) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have := bits_pos b i
  simp only [bits];omega

noncomputable def stages (b : ℕ → Bool) : (i : ℕ) → Stage (bits b i)
  | 0 => seed
  | i+1 => (extend (bits_pos b i) (Nat.le_add_right _ ((b i).toNat)) (stages b i)).choose

theorem stages_extend (b : ℕ → Bool) (i : ℕ) :
    Extends (n:=width b i) (stages b i) (stages b (i+1)) :=
  (extend (bits_pos b i) (Nat.le_add_right _ ((b i).toNat)) (stages b i)).choose_spec

end Green51FibreLaws
#print axioms Green51FibreLaws.stages_extend
