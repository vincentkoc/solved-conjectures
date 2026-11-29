import Erdos722DiagonalLatinSquares
import Erdos722ReducedLatinRows

/-! # Enumerating the difference tables of diagonal Latin cubes -/
namespace Erdos722.DiagonalPeriods

open LatinFillings

abbrev RowTuple := ℕ × ℕ × ℕ × ℕ

def candidates : List RowTuple := latinRows.flatMap fun a =>
  (latinRows.filter (apart a)).flatMap fun b =>
  (latinRows.filter fun c => apart a c && apart b c).flatMap fun c =>
  (latinRows.filter fun d => apart a d && apart b d && apart c d).map fun d => (a,b,c,d)

def packSquare (f : SquareTable) : RowTuple := (rowCode (f 0),rowCode (f 1),rowCode (f 2),rowCode (f 3))

def readSquare (r : RowTuple) (i j : S) : S := entry (![r.1,r.2.1,r.2.2.1,r.2.2.2] i) j

theorem read_pack (f : SquareTable) : readSquare (packSquare f) = f := by
  funext i j
  fin_cases i <;> apply entry_code

theorem listed {f : SquareTable} (h : GoodSquare f) : packSquare f ∈ candidates := by
  have mem (i : S) := code_mem (h.1 i)
  have dis {i j : S} (hij : i≠j) : apart (rowCode (f i)) (rowCode (f j))=true := by
    apply (apart_iff _ (mem i) _ (mem j)).mpr
    intro t
    simpa only [entry_code] using (h.2.1 t).ne hij
  unfold candidates
  simp only [List.mem_flatMap,List.mem_filter,List.mem_map,Bool.and_eq_true]
  exact ⟨_,mem 0,_,⟨mem 1,dis (i:=0) (j:=1) (by decide)⟩,_,
    ⟨mem 2,dis (i:=0) (j:=2) (by decide),dis (i:=1) (j:=2) (by decide)⟩,_,
    ⟨mem 3,⟨dis (i:=0) (j:=3) (by decide),dis (i:=1) (j:=3) (by decide)⟩,
      dis (i:=2) (j:=3) (by decide)⟩,rfl⟩

instance (f : SquareTable) : Decidable (GoodSquare f) := by
  unfold GoodSquare Function.Injective
  infer_instance

def diagonalCodes := candidates.filter (fun r => decide (GoodSquare (readSquare r)))

theorem diagonal_listed {f : SquareTable} (h : GoodSquare f) : packSquare f ∈ diagonalCodes := by
  exact List.mem_filter.mpr ⟨listed h,by simpa [read_pack] using h⟩

#print axioms listed
#print axioms diagonal_listed
end Erdos722.DiagonalPeriods
