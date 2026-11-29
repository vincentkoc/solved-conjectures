import Green51RetractionBoundary

/-! # Packing Fano lines into slots of lengths one, three and five -/

namespace Green51FanoLinePacking
open Finset Green53ParityThreshold Green51RetractionBoundary
abbrev J := ↥seven

def Feasible (t g : ℕ) : Prop :=
  ∃ label : J → Fin t → Fin g, ∃ form : Fin g → V →ₗ[F] F,
    ∀ j i, (∑ a, if label j a=i then (1:F) else 0) = 1+form i j

theorem add {u v g h : ℕ} (a : Feasible u g) (b : Feasible v h) :
    Feasible (u+v) (g+h) := by
  obtain ⟨l,f,hl⟩ := a
  obtain ⟨m,k,hm⟩ := b
  let L (j:J) (x:Fin (u+v)) : Fin (g+h) := finSumFinEquiv
    ((finSumFinEquiv.symm x).map (l j) (m j))
  let B (i:Fin (g+h)) := (finSumFinEquiv.symm i).elim f k
  refine ⟨L,B,fun j i => ?_⟩
  obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective i
  rw [←Equiv.sum_comp finSumFinEquiv]
  have dis (i:Fin g) (j:Fin h) : Fin.castAdd h i ≠ Fin.natAdd g j := by
    intro eq
    have val := congrArg Fin.val eq
    change i.val=g+j.val at val
    omega
  have rev (j:Fin h) (i:Fin g) := (dis i j).symm
  cases a with
  | inl i => rw [Fintype.sum_sum_type]; simpa [L,B,dis,rev] using hl j i
  | inr i => rw [Fintype.sum_sum_type]; simpa [L,B,dis,rev] using hm j i

def mask (a : Fin 8) (i : Fin 3) : F :=
  if a.val.testBit i.val then 1 else 0

def linear (a:Fin 8) : V →ₗ[F] F :=
  ∑ i:Fin 3, mask a i • LinearMap.proj i

def rowIndex (x:V) : Fin 8 :=
  ⟨((x 0).val+2*(x 1).val+4*(x 2).val)%8, Nat.mod_lt _ (by decide)⟩

theorem one : Feasible 1 1 := by
  refine ⟨fun _ _ => 0,fun _ => 0,?_⟩
  decide +kernel

def tripleTable : Fin 8 → Fin 3 → Fin 7 := ![![0,0,0],![1,3,5],![0,3,4],![2,3,6],![0,1,2],![1,4,6],![0,5,6],![2,4,5]]
theorem three : Feasible 3 7 := by
  refine ⟨fun j => tripleTable (rowIndex j),fun i => linear ⟨i.val+1,by omega⟩,?_⟩
  decide +kernel

def fiveTable : Fin 8 → Fin 5 → Fin 11 := ![![0,0,0,0,0],![1,3,5,0,0],![0,3,4,7,9],![2,3,6,8,10],![0,1,2,7,8],![1,4,6,9,10],![0,5,6,7,10],![2,4,5,8,9]]
def fiveForms : Fin 11 → Fin 8 := ![1,2,3,4,5,6,7,1,3,5,7]

theorem five : Feasible 5 11 := by
  refine ⟨fun j => fiveTable (rowIndex j),fun i => linear (fiveForms i),?_⟩
  decide +kernel
end Green51FanoLinePacking

#print axioms Green51FanoLinePacking.J
#print axioms Green51FanoLinePacking.Feasible
#print axioms Green51FanoLinePacking.add
#print axioms Green51FanoLinePacking.mask
#print axioms Green51FanoLinePacking.linear
#print axioms Green51FanoLinePacking.rowIndex
#print axioms Green51FanoLinePacking.one
#print axioms Green51FanoLinePacking.tripleTable
#print axioms Green51FanoLinePacking.three
#print axioms Green51FanoLinePacking.fiveTable
#print axioms Green51FanoLinePacking.fiveForms
#print axioms Green51FanoLinePacking.five
