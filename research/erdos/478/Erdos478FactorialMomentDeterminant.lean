import Erdos478SeparatedMomentDeterminant
import Erdos478VariableEndpointExtension
import Mathlib.Logic.Equiv.Fin.Basic

/-! Consecutive equal-length rows of factorial-gap endpoints satisfy the field separation used by the determinant. -/
namespace Erdos478.SparseCoordinates
open Finset Polynomial QuadraticPencils LocalSpacing
noncomputable section

def endpointRows {R : Type*} {t s : ℕ} (z : Fin (t*s) → R) (i : Fin t) (j : Fin s) : R :=
  z (finProdFinEquiv (i,j))

theorem row_index_before {t s : ℕ} {i j : Fin t} (h : i<j) (l m : Fin s) :
    finProdFinEquiv (i,l) < finProdFinEquiv (j,m) := by
  change l.val+s*i.val<m.val+s*j.val
  have inc := Nat.mul_le_mul_left s (show i.val+1≤j.val from h)
  rw [Nat.mul_succ] at inc
  have := l.isLt
  omega

theorem factorial_moment_det {K : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    {t s d : ℕ} (r k : Fin (t*s) → ℕ) (z : Fin (t*s) → K)
    (large : ∀ i,d<k i) (sep : ∀ i j,i<j → (k i)^2<k j)
    (roots : ∀ i,aeval (z i) (translatedGap ℚ (r i) (k i))=0)
    (e : Fin t → ℕ) (inj : Function.Injective e) (pos : ∀ i,0<e i) (small : ∀ i,e i≤d)
    (a : Fin t → Fin s → ℤ) (row : ∀ i,a i≠0) :
    (momentMatrix e a (endpointRows z)).det≠0 := by
  apply separated_moment_det e inj pos small a row (endpointRows z)
    (fun i j => precedingField z (finProdFinEquiv (i,j)))
  · intro i j h l m
    exact mem_precedingField z (row_index_before h l m)
  · intro i l m h
    apply mem_precedingField
    exact Nat.add_lt_add_right h _
  · exact fun i j => ProjectiveErasures.preceding_degree_above d r k z large sep roots _

#print axioms row_index_before
#print axioms factorial_moment_det
end
end Erdos478.SparseCoordinates
