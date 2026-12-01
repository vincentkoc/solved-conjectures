import Green51CubeMonomialPolarization
import Green51PolarExponentVectors

/-! # Binary expansions of the exponents in a normalized cubic shear -/

open scoped Pointwise

open Finset Green51ReciprocalCubes
open scoped Classical BigOperators

namespace Green51ReducedTrace

def bits (t : ℕ) (j : Fin (t+1)) : ℕ := if j.val = 0 then 0 else j.val+1

theorem bits_injective (t : ℕ) : Function.Injective (bits t) := by
  intro i j eq
  apply Fin.ext
  by_cases zi : i.val = 0 <;> by_cases zj : j.val = 0 <;> simp [bits,zi,zj] at eq ⊢ <;> omega

theorem bits_le (t : ℕ) (j : Fin (t+1)) : bits t j ≤ t+1 := by
  have inside := j.isLt
  unfold bits
  split <;> omega

private theorem geom (t : ℕ) : (∑ i : Fin t,(2:ℕ)^(i.val+2))+4 = 4*2^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,pow_succ (2:ℕ) t,pow_add (2:ℕ) t 2]
    omega

theorem weight_bits (t : ℕ) : weight (bits t) = 4*2^t-3 := by
  rw [weight,Fin.sum_univ_succ]
  simp only [bits,Fin.val_zero,if_pos rfl,pow_zero,Fin.val_succ,Nat.succ_ne_zero,ite_true,ite_false]
  change 1+(∑ i : Fin t,(2:ℕ)^(i.val+2)) = _
  have g := geom t
  omega

def tower {K : Type*} [Field K] (t : ℕ) (c : ℕ → K) (x : K) : K :=
  ∑ j∈range t,c j*x^(4*2^j-3)

theorem short_tower {K : Type*} [Field K] [CharP K 2] (t : ℕ) (c : ℕ → K) (h : Fin (t+1) → K) (x : K) :
    cubeSum (tower t c) (t+1) h x = 0 := by
  unfold tower
  rw [cube_sum_family]
  apply sum_eq_zero
  intro j hj
  have small : Fintype.card (Fin (j+1)) < t+1 := by simpa using mem_range.mp hj
  rw [cube_scaled,←weight_bits j]
  change c j*cubeSum (fun y => y^(∑ i,2^(bits j i))) (t+1) h x = 0
  rw [short_power (bits j) small,mul_zero]

end Green51ReducedTrace

#print axioms Green51ReducedTrace.bits_injective
#print axioms Green51ReducedTrace.bits_le
#print axioms Green51ReducedTrace.weight_bits
#print axioms Green51ReducedTrace.short_tower
