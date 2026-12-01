import Green51PolarMonomialDegrees
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finsupp.Fintype

/-! # Exponent vectors of the trace-rotated polarization -/


open Finset Fintype
open scoped Classical BigOperators

namespace Green51ReducedTrace

variable {s : ℕ}

def weight (b : Fin (s+1) → ℕ) : ℕ := ∑ i,2^(b i)

theorem weight_reindex (b : Fin (s+1) → ℕ) (e : Equiv.Perm (Fin (s+1))) :
    weight b = 2^(b (e 0)) + ∑ i : Fin s,2^(b (e i.succ)) := by
  rw [weight,←Equiv.sum_comp e (fun i => (2:ℕ)^(b i)),Fin.sum_univ_succ]

noncomputable def exponent (b : Fin (s+1) → ℕ) (e : Equiv.Perm (Fin (s+1))) (L : ℕ) : Fin s →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => 2^(L-b (e 0)+b (e i.succ)))

theorem exponent_apply (b : Fin (s+1) → ℕ) (e : Equiv.Perm (Fin (s+1))) (L : ℕ) (i : Fin s) :
    exponent b e L i = 2^(L-b (e 0)+b (e i.succ)) := rfl

theorem exponent_total (b : Fin (s+1) → ℕ) (e : Equiv.Perm (Fin (s+1))) (L : ℕ) :
    (∑ i : Fin s,exponent b e L i) = (weight b-2^(b (e 0)))*2^(L-b (e 0)) := by
  rw [weight_reindex b e,Nat.add_sub_cancel_left]
  simp only [exponent_apply,pow_add,←mul_sum]
  exact Nat.mul_comm ..

theorem maximal_index (b c : Fin (s+1) → ℕ) (e g : Equiv.Perm (Fin (s+1))) (L : ℕ)
    (top : weight b ≤ weight c) (large : 1 < weight c) (zero : c (g 0) = 0)
    (same : exponent b e L = exponent c g L) : weight b = weight c ∧ b (e 0) = 0 := by
  have equal := congrArg (fun z : Fin s →₀ ℕ => ∑ i,z i) same
  simp only [exponent_total,zero,pow_zero,Nat.sub_zero] at equal
  exact (peak_eq top large).mp equal

end Green51ReducedTrace

#print axioms Green51ReducedTrace.weight_reindex
#print axioms Green51ReducedTrace.exponent_apply
#print axioms Green51ReducedTrace.exponent_total
#print axioms Green51ReducedTrace.maximal_index
