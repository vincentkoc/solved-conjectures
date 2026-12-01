import Mathlib

/-! On a finite cyclic grid, each power of a Fourier sum averages to the
weighted count of the words whose total frequency vanishes. -/

open Finset AddChar ZMod

namespace Erdos510FiniteWordQuadrature

variable {N : ℕ} [NeZero N]

theorem character_sum (t : ZMod N) :
    ∑ i : ZMod N, stdAddChar (t*i) = if t=0 then (N:ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  · exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar N h)

theorem character_product {ι : Type*} (s : Finset ι) (a : ι → ZMod N) (t : ZMod N) :
    ∏ i ∈ s,stdAddChar (a i*t) = stdAddChar ((∑ i ∈ s,a i)*t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [prod_insert hi,sum_insert hi,ih,add_mul,map_add_eq_mul]

noncomputable def coefficient {ι : Type*} [Fintype ι] (a : ι → ZMod N) (w : ι → ℂ) (m : ℕ) : ℂ :=
  ∑ v : Fin m → ι, if (∑ i,a (v i))=0 then ∏ i,w (v i) else 0

theorem quadrature {ι : Type*} [Fintype ι] (a : ι → ZMod N) (w : ι → ℂ) (m : ℕ) :
    ∑ t : ZMod N,(∑ i,w i*stdAddChar (a i*t))^m = N*coefficient a w m := by
  classical
  simp only [Fintype.sum_pow,prod_mul_distrib,character_product]
  rw [sum_comm]
  unfold coefficient
  rw [mul_sum]
  apply sum_congr rfl
  intro v _
  rw [← mul_sum,character_sum]
  split_ifs <;> ring

end Erdos510FiniteWordQuadrature
