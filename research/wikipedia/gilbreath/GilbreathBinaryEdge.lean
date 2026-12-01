import GilbreathColumnResidues

/-! The edge of the binary difference triangle is an involution and commutes with binary sections. -/
namespace Gilbreath.ColumnResidues

abbrev Stream := ℕ → ZMod 2

def edge (x : Stream) (n : ℕ) : ZMod 2 := triangle x n 0

def sectionBit (i : ℕ) (x : Stream) (n : ℕ) : ZMod 2 := x (2*n+i)

private theorem two_cancel : ∀ z : ZMod 2, z+z=0 := by decide

theorem triangle_add (x y : Stream) (k n : ℕ) :
    triangle (x+y) k n=triangle x k n+triangle y k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [triangle,ih]; abel

theorem triangle_shift (x : Stream) (k n j : ℕ) :
    triangle (fun i => x (i+j)) k n=triangle x k (n+j) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [triangle,ih,show n+1+j=n+j+1 by omega]

theorem transpose (x : Stream) (k n : ℕ) : triangle (edge x) k n=triangle x n k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [triangle,ih,ih,triangle,← add_assoc,two_cancel,zero_add]

theorem edge_involution (x : Stream) : edge (edge x)=x := by
  ext n
  exact transpose x n 0

private theorem two_steps (x : Stream) (k n : ℕ) :
    triangle x (k+2) n=triangle x k n+triangle x k (n+2) := by
  change (triangle x k n+triangle x k (n+1))+
    (triangle x k (n+1)+triangle x k (n+2))=_
  rw [add_assoc,← add_assoc (triangle x k (n+1)),two_cancel,zero_add]

theorem even_depth (x : Stream) (k j n : ℕ) :
    triangle x (2*k) (2*n+j)=triangle (sectionBit j x) k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,two_steps,triangle,ih,← ih (n+1)]
    congr 2
    omega

theorem edge_even (x : Stream) : sectionBit 0 (edge x)=edge (sectionBit 0 x) := by
  funext n
  exact even_depth x n 0 0

theorem edge_odd (x : Stream) : sectionBit 1 (edge x)=edge (sectionBit 0 x+sectionBit 1 x) := by
  funext n
  change triangle x (2*n+1) 0=_
  rw [triangle]
  change triangle x (2*n) (2*0+0)+triangle x (2*n) (2*0+1)=
    triangle (sectionBit 0 x+sectionBit 1 x) n 0
  rw [even_depth,even_depth,triangle_add]

#print axioms Gilbreath.ColumnResidues.transpose
#print axioms Gilbreath.ColumnResidues.edge_involution
#print axioms Gilbreath.ColumnResidues.edge_even
#print axioms Gilbreath.ColumnResidues.edge_odd
end Gilbreath.ColumnResidues
