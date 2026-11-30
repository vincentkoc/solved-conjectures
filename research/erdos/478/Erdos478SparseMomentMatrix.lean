import Erdos478QuadraticPencilMinor
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Linear relations on sparse polynomial values give a singular matrix of endpoint moments. -/
namespace Erdos478.SparseCoordinates
open Finset Matrix QuadraticPencils
noncomputable section

def sparseValue {R : Type*} [CommRing R] {t : ℕ} (e : Fin t → ℕ) (c : Fin t → R) (x : R) : R :=
  ∑ j,c j*x^(e j)

def momentMatrix {R : Type*} [CommRing R] {s t : ℕ} (e : Fin t → ℕ)
    (a : Fin t → Fin s → ℤ) (z : Fin t → Fin s → R) : Matrix (Fin t) (Fin t) R :=
  fun i j => moment (e j) (a i) (z i)

theorem moment_mulVec {R : Type*} [CommRing R] {s t : ℕ} (e : Fin t → ℕ) (c : Fin t → R)
    (a : Fin t → Fin s → ℤ) (z : Fin t → Fin s → R) (i : Fin t) :
    (momentMatrix e a z).mulVec c i=∑ l,(a i l:R)*sparseValue e c (z i l) := by
  simp only [mulVec,dotProduct,momentMatrix,moment,sparseValue,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro j _
  ring

theorem det_zero_of_relations {F : Type*} [Field F] {s t : ℕ} (e : Fin t → ℕ)
    (c : Fin t → F) (nc : c≠0) (a : Fin t → Fin s → ℤ) (z : Fin t → Fin s → F)
    (rel : ∀ i,∑ l,(a i l:F)*sparseValue e c (z i l)=0) : (momentMatrix e a z).det=0 := by
  by_contra hn
  have unit := (momentMatrix e a z).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hn)
  apply nc
  apply Matrix.mulVec_injective_of_isUnit unit
  ext i
  rw [moment_mulVec,rel,Matrix.mulVec_zero]
  rfl

theorem map_moment_det {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {s t : ℕ} (e : Fin t → ℕ) (a : Fin t → Fin s → ℤ) (z : Fin t → Fin s → R) :
    f (momentMatrix e a z).det=(momentMatrix e a (fun i l => f (z i l))).det := by
  rw [f.map_det]
  apply congrArg Matrix.det
  ext i j
  exact map_moment f _ _ _

#print axioms moment_mulVec
#print axioms det_zero_of_relations
#print axioms map_moment_det
end
end Erdos478.SparseCoordinates
