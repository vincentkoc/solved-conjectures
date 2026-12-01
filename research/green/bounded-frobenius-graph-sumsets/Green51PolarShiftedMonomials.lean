import Green51CubeMonomialPolarization
import Green51PolarExponentVectors

/-! # Polarized monomial rows in a distinguished direction -/

open scoped Pointwise

open Finset Fintype Green51ReciprocalCubes
open scoped Classical BigOperators

namespace Green51ReducedTrace

variable {K : Type*} [Field K] [CharP K 2] {s : ℕ}

theorem reindexed_power (b : Fin (s+1) → ℕ) (h : Fin (s+1) → K) (x : K) :
    cubeSum (fun y => y^(weight b)) (s+1) h x =
      ∑ e : Equiv.Perm (Fin (s+1)),∏ j,(h j)^(2^(b (e j))) := by
  rw [weight,full_power b (Fintype.card_fin _) h x]
  calc _ = ∑ e : Equiv.Perm (Fin (s+1)),∏ j,(h j)^(2^(b (e.symm j))) := by
             apply Finset.sum_congr rfl
             intro e _
             simpa using e.prod_comp (fun j => (h j)^(2^(b (e.symm j))))
       _ = _ := (Equiv.symmEquiv _ _).sum_comp (fun e => ∏ j,(h j)^(2^(b (e j))))

def term (c : K) (b : Fin (s+1) → ℕ) (e : Equiv.Perm (Fin (s+1))) (h : Fin s → K) : K :=
  c*∏ i,(h i)^(2^(b (e i.succ)))

theorem shifted_power (c : K) (b : Fin (s+1) → ℕ) (h : Fin s → K) (z x : K) :
    cubeSum (fun y => c*y^(weight b)) (s+1) (Fin.cons z h) x =
      ∑ e : Equiv.Perm (Fin (s+1)),term c b e h * z^(2^(b (e 0))) := by
  rw [cube_scaled,reindexed_power,mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [Fin.prod_univ_succ]
  simp only [term,Fin.cons_zero,Fin.cons_succ]
  ring

end Green51ReducedTrace

#print axioms Green51ReducedTrace.reindexed_power
#print axioms Green51ReducedTrace.shifted_power
