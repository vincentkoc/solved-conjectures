import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic

/-! Repeated Rolle and the highest coefficient of a real interpolant. -/
namespace Green33PolynomialCurvature
open Finset Polynomial Set
open scoped Classical

/-- A derivative chain over a closed interval with r+1 ordered zeros
in its first member has a zero in its r-th member on the same interval. -/
theorem repeated_rolle (r:ℕ) (F:ℕ→ℝ→ℝ) (nodes:Fin (r+1)→ℝ) (strict:StrictMono nodes)
    (l u:ℝ) (inside:∀ i,nodes i∈Icc l u) (zeros:∀ i,F 0 (nodes i)=0)
    (der:∀ j<r,∀ x∈Icc l u,HasDerivAt (F j) (F (j+1) x) x) :
    ∃ x∈Icc l u,F r x=0 := by
  induction r generalizing F with
  | zero => exact ⟨nodes 0,inside 0,zeros 0⟩
  | succ r ih =>
    have each (i:Fin (r+1)) : ∃ y∈Ioo (nodes i.castSucc) (nodes i.succ),F 1 y=0 := by
      have lt:=strict i.castSucc_lt_succ
      have inc:Icc (nodes i.castSucc) (nodes i.succ)⊆Icc l u:=
        Icc_subset_Icc (inside i.castSucc).1 (inside i.succ).2
      obtain ⟨y,between,zero⟩:=exists_deriv_eq_zero lt
        (fun x hx=>(der 0 (Nat.succ_pos _) x (inc hx)).continuousAt.continuousWithinAt)
        ((zeros i.castSucc).trans (zeros i.succ).symm)
      exact ⟨y,between,(der 0 (Nat.succ_pos _) y (inc ⟨between.1.le,between.2.le⟩)).deriv.symm.trans zero⟩
    choose y between van using each
    apply ih (fun j=>F (j+1)) y
    · intro i j lt
      have order:i.succ≤j.castSucc:=by exact (show i.val+1≤j.val from lt)
      exact (between i).2.trans_le ((strict.monotone order).trans (between j).1.le)
    · intro i;exact ⟨(inside i.castSucc).1.trans (between i).1.le,(between i).2.le.trans (inside i.succ).2⟩
    · exact van
    · intro j hj x hx
      exact der (j+1) (by omega) x hx

#print axioms repeated_rolle
end Green33PolynomialCurvature
