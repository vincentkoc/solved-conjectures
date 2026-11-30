import Green51SparseMatchedCube
import Green51DenseDoubleDimension

/-! # Exact square-root cardinality in every large dimension -/

open scoped Pointwise

open Finset Module Green53BasisHoles
namespace Green51SparseFlatMatchings
open scoped Classical Pointwise
local notation "F" => ZMod 2

theorem critical_dense {n : ℕ} (large : 2^28+8 ≤ n) :
    ∃ A : Finset (Cube n), A.card=2^((n+1)/2) ∧ 2^n ≤ 512*(A+A).card ∧
      maxCosetDim F (Cube n) (↑(A+A):Set _) ≤ cut_dim n + 7 := by
  let m := (n-12)/2
  let d := 2*m+6
  let l := n-d
  have minN : 12≤n := by norm_num at large;omega
  have dims : d+l=n := by dsimp [d,l,m];omega
  have lift : l≤7 := by dsimp [d,l,m];omega
  have base : 2^28≤d := by dsimp [d,m];omega
  have eq : m+l=(n+1)/2 := by dsimp [l,d,m];omega
  obtain ⟨A,sz,mass,rank⟩ := cube_sample m base
  obtain ⟨B,sB,mB,rB⟩ := Green51SidonThinning.full_lift l A
  have sizeB : B.card=2^((n+1)/2) := by rw [sB,sz,←pow_add,eq]
  have denseB : 2^(d+l)≤512*(B+B).card := by
    rw [mB,pow_add,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ mass
  have rankB := rB.trans (Nat.add_le_add (rank.trans (cut_mono (by omega : d≤n))) lift)
  have result : ∃ C : Finset (Cube (d+l)), C.card=2^((d+l+1)/2) ∧ 2^(d+l)≤512*(C+C).card ∧
      maxCosetDim F (Cube (d+l)) (↑(C+C):Set _) ≤ cut_dim (d+l)+7 :=
    ⟨B,sizeB.trans (congrArg (fun j : ℕ => 2^((j+1)/2)) dims.symm),denseB,
      rankB.trans_eq (congrArg (fun j : ℕ => cut_dim j+7) dims.symm)⟩
  exact dims ▸ result

theorem upper_and_lower {n : ℕ} (large : 2^28+8 ≤ n) :
    ∃ A : Finset (Cube n), A.card=2^((n+1)/2) ∧ 2^n ≤ 512*(A+A).card ∧
      Nat.log 2 n-4 ≤ maxCosetDim F (Cube n) (↑(A+A):Set _) ∧
      maxCosetDim F (Cube n) (↑(A+A):Set _) ≤ cut_dim n+7 := by
  obtain ⟨A,sz,mass,rank⟩ := critical_dense large
  refine ⟨A,sz,mass,?_,rank⟩
  let r := Nat.log 2 n-4
  have four : 4 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by norm_num at large ⊢;omega)
  have eq : Nat.log 2 n=r+4 := by dsimp [r];omega
  have above := Nat.pow_log_le_self 2 (show n≠0 by omega)
  rw [eq,pow_add] at above
  have sr : r≤2^r := (Nat.lt_pow_self (by decide : 1<2)).le
  apply Green51SidonThinning.forced_dimension (b:=9) (A+A) (by simpa using mass)
  change 10*2^r+r≤n
  norm_num at above
  omega

end Green51SparseFlatMatchings

#print axioms Green51SparseFlatMatchings.critical_dense
#print axioms Green51SparseFlatMatchings.upper_and_lower
