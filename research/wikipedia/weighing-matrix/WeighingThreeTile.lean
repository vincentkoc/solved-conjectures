import WeighingThreeSupports
import Mathlib.Data.Matrix.Block

/-! Filling two equally large finite index sets, of cardinal divisible by four, with weight-three rows. -/

set_option pp.fullNames true

namespace WeighingMatrix.ThreeStability

open Matrix Finset

def tile : Square 4 := !![0,1,1,1; -1,0,1,-1; -1,-1,0,1; -1,1,-1,0]

theorem tile_original : IsWeighingMatrix 3 tile := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · ext i j
    fin_cases i <;> fin_cases j <;> decide

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]

theorem tile_filling {k : ℕ} (ha : Fintype.card α=4*k) (hb : Fintype.card β=4*k) :
    ∃ F : Matrix α β ℤ, (∀ i j,F i j= -1 ∨ F i j=0 ∨ F i j=1) ∧
      ∀ i j,∑ c,F i c*F j c=if i=j then 3 else 0 := by
  classical
  let e := Fintype.equivOfCardEq (α:=α) (β:=Fin 4 × Fin k) (by simpa using ha)
  let f := Fintype.equivOfCardEq (α:=β) (β:=Fin 4 × Fin k) (by simpa using hb)
  let B : Matrix (Fin 4 × Fin k) (Fin 4 × Fin k) ℤ := blockDiagonal fun _ => tile
  have hB : B*B.transpose=(3:ℤ) • 1 := by
    unfold B
    rw [blockDiagonal_transpose,← blockDiagonal_mul]
    simp only [tile_original.2]
    change blockDiagonal ((3:ℤ) • (1 : Fin k → Square 4))=_
    rw [blockDiagonal_smul,blockDiagonal_one]
  refine ⟨B.submatrix e f,?_,?_⟩
  · intro i j
    change B (e i) (f j)= -1 ∨ B (e i) (f j)=0 ∨ B (e i) (f j)=1
    unfold B
    rw [blockDiagonal_apply]
    split
    · apply tile_original.1
    · simp
  · intro i j
    change (∑ c,B (e i) (f c)*B (e j) (f c))=_
    rw [f.sum_comp (fun c => B (e i) c*B (e j) c)]
    change (B*B.transpose) (e i) (e j)=_
    rw [hB]
    by_cases h : i=j <;> simp [e.injective.eq_iff,h]

#print axioms WeighingMatrix.ThreeStability.tile_filling

end WeighingMatrix.ThreeStability
