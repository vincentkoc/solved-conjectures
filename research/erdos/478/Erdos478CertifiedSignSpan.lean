import Erdos478GapDiscriminantInputs
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! A binary left inverse for the quadratic character measurements. -/

namespace Erdos478.DiscriminantCharacters
open Finset Matrix

def characterBit : Fin 14 → Fin 14 → ℕ := ![
  ![1,1,0,0,0,1,0,1,1,0,0,0,0,1],
  ![1,0,1,1,1,1,1,0,1,1,0,0,1,0],
  ![1,1,0,0,1,1,0,1,1,0,0,0,0,0],
  ![0,1,0,0,0,1,0,0,1,1,0,1,1,1],
  ![1,0,0,0,1,1,1,0,0,0,1,1,1,1],
  ![1,1,0,0,1,0,0,1,0,1,1,1,0,1],
  ![0,1,0,0,1,1,0,1,0,1,1,1,1,0],
  ![0,1,0,0,0,0,0,1,1,1,1,1,0,1],
  ![1,0,1,0,0,0,1,1,1,0,1,0,0,0],
  ![0,1,0,0,0,1,0,1,1,1,0,0,0,0],
  ![1,1,1,0,1,0,0,0,1,0,0,0,1,0],
  ![1,1,1,0,0,0,1,0,1,0,1,1,1,1],
  ![0,1,1,0,0,0,0,0,0,1,0,0,1,0],
  ![0,1,0,1,0,1,0,0,1,0,0,0,0,0]]

def inverseEntry : Matrix (Fin 14) (Fin 14) (ZMod 2) := ![
  ![1,0,0,0,1,0,1,1,0,1,0,1,1,0],
  ![0,0,0,1,0,0,0,0,1,1,0,1,0,0],
  ![0,1,0,1,1,1,0,0,1,0,1,1,1,1],
  ![1,1,1,1,1,0,1,0,1,0,0,1,1,0],
  ![1,0,1,0,1,1,1,0,0,0,1,1,0,0],
  ![1,1,0,0,1,0,1,0,0,0,1,0,0,1],
  ![0,1,1,0,0,1,0,1,0,1,1,0,0,1],
  ![1,1,1,1,1,1,1,1,1,1,1,1,0,1],
  ![0,0,1,0,0,0,0,0,0,1,1,0,1,0],
  ![0,0,0,0,0,1,0,1,0,0,1,0,1,0],
  ![0,1,1,0,1,1,0,1,1,0,0,1,1,1],
  ![1,0,1,0,1,0,0,0,1,1,0,0,1,0],
  ![0,1,0,0,1,0,0,1,0,1,0,0,1,1],
  ![0,0,0,0,1,1,1,0,0,0,1,1,0,0]]

def characterMatrix : Matrix (Fin 14) (Fin 14) (ZMod 2) := fun i j ↦ characterBit i j

theorem power_table (i j : Fin 14) :
    (residues i j)^((modulusAt i-1)/2)%modulusAt i =
      (if characterBit i j = 0 then 1 else modulusAt i-1) ∧
    characterBit i j ≤ 1 ∧ 0 < residues i j ∧ residues i j < modulusAt i := by
  revert i j
  decide +kernel

theorem left_inverse : inverseEntry*characterMatrix = 1 := by
  decide +kernel

/-- An even character sum at all fourteen primes forces the subset to be empty. -/
theorem separate_subset (S : Finset (Fin 14))
    (hs : ∀ i, Even (∑ j ∈ S, characterBit i j)) : S = ∅ := by
  let v (j : Fin 14) : ZMod 2 := if j ∈ S then 1 else 0
  have hv : characterMatrix *ᵥ v = 0 := by
    funext i
    have h : ((∑ j ∈ S, characterBit i j : ℕ) : ZMod 2) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (even_iff_two_dvd.mp (hs i))
    simpa [Matrix.mulVec,dotProduct,v,characterMatrix,mul_ite] using h
  have hx : v = 0 := by
    calc
      v = (1 : Matrix (Fin 14) (Fin 14) (ZMod 2)) *ᵥ v := (one_mulVec _).symm
      _ = inverseEntry *ᵥ (characterMatrix *ᵥ v) := by rw [mulVec_mulVec,left_inverse]
      _ = 0 := by rw [hv,mulVec_zero]
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  have hi' := congrFun hx i
  simp [v,hi] at hi'

#print axioms power_table
#print axioms left_inverse
#print axioms separate_subset
end Erdos478.DiscriminantCharacters
