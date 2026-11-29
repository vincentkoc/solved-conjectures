import Erdos722DiagonalSquareRows

/-! # The sixteen possible period spaces of a diagonal-equivariant cube -/
namespace Erdos722.DiagonalPeriods

open Finset LatinFillings

/-- Three nonzero binary linear combinations of the two differences. -/
def direction (i : Fin 3) (p : S × S) : S := ![p.1,p.2,p.1 ^^^ p.2] i

def directionKernel (i : Fin 3) : Finset (S × S) := univ.filter fun p => direction i p = 0

def colourKernel (w : S) : Finset (S × S) :=
  univ.filter fun p => (p.1=0 ∨ p.1=w) ∧ (p.2=0 ∨ p.2=w)

def lineKernel (i : Fin 3) (w : S) : Finset (S × S) :=
  univ.filter fun p => direction i p = 0 ∨ direction i p = w

/-- A two-dimensional space fixes one direction or one colour. A hyperplane reads one of each. -/
def allowedPeriods : Finset (Finset (S × S)) :=
  {univ} ∪ (univ : Finset (Fin 3)).image directionKernel ∪
    (univ.erase (0:S)).image colourKernel ∪
    ((univ : Finset (Fin 3)) ×ˢ (univ.erase (0:S))).image (fun p => lineKernel p.1 p.2)

theorem sixteen_spaces : allowedPeriods.card = 16 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem exact_list : (diagonalCodes.map (fun r => periods (readSquare r))).toFinset =
    allowedPeriods := by decide +kernel

theorem square_periods {f : SquareTable} (h : GoodSquare f) :
    periods f ∈ allowedPeriods := by
  rw [← exact_list,List.mem_toFinset,List.mem_map]
  exact ⟨packSquare f,diagonal_listed h,by rw [read_pack]⟩

theorem realize_periods {V : Finset (S × S)} (h : V∈allowedPeriods) :
    ∃ q : Quasigroup, Diagonal q.val ∧ periods (q.val 0)=V := by
  rw [← exact_list,List.mem_toFinset,List.mem_map] at h
  obtain ⟨r,hr,eq⟩ := h
  let f := readSquare r
  have good : GoodSquare f := by simpa [f] using (List.mem_filter.mp hr).2
  refine ⟨⟨fromSquare f,latin_of_good good⟩,diagonal_fromSquare f,?_⟩
  have slice : fromSquare f 0=f := by
    funext y z
    simp only [fromSquare,Fin.xor_zero,Fin.xor_comm (0:S),Fin.xor_zero]
  exact (congrArg periods slice).trans eq

#print axioms sixteen_spaces
#print axioms square_periods
#print axioms realize_periods
end Erdos722.DiagonalPeriods
