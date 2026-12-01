import BassTraceFrobeniusTransport
import Mathlib.Data.Matrix.Basis

/-! A characteristic-prime idempotent matrix has Frobenius-stable rank vector. -/

set_option pp.fullNames true

open Matrix Finset
namespace Arxiv.«math.0703548».PrimeCycles

variable {R G n : Type*} [CommRing R] [Group G] [Fintype n] [DecidableEq n]
variable {p : ℕ} [Fact p.Prime] [CharP R p]

theorem diagonal_power {S : Type*} [Ring S] (i : n) (x : S) (k : ℕ) :
    (single i i x : Matrix n n S)^(k+1) = single i i (x^(k+1)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ _ (k+1),ih,single_mul_single_same,←pow_succ]

theorem off_diagonal_power {S : Type*} [Ring S] {i j : n} (h : i ≠ j) (x : S) (k : ℕ) :
    (single i j x : Matrix n n S)^(k+2) = 0 := by
  rw [pow_add,pow_two,single_mul_single_of_ne x i j i h.symm x, mul_zero]

theorem rankVector_power (A : Matrix n n (MonoidAlgebra R G)) :
    rankVector (A^p) = transport p (rankVector A) := by
  let T := tracedPower (rankVector : Matrix n n (MonoidAlgebra R G) →+ _) rankVector_cyclic p
  let U := (transport p).comp (rankVector : Matrix n n (MonoidAlgebra R G) →+ _)
  change T A = U A
  conv_lhs => rw [matrix_eq_sum_single A]
  conv_rhs => rw [matrix_eq_sum_single A]
  simp only [map_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  change rankVector (single i j (A i j) ^ p) = transport p (rankVector (single i j (A i j)))
  have hp : p.Prime := Fact.out
  by_cases eq : i=j
  · subst j
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    have e : (single i i (A i i) : Matrix n n _)^p = single i i (A i i ^p) := by
      rw [hk];exact diagonal_power i _ _
    rw [e]
    change classVector (trace _) = transport p (classVector (trace _))
    simp [classVector_power]
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hp.two_le
    have e : (single i j (A i j) : Matrix n n _)^p = 0 := by
      rw [hk, Nat.add_comm 2 k];exact off_diagonal_power eq _ _
    rw [e,map_zero]
    change 0 = transport p (classVector (trace _))
    rw [trace_single_eq_of_ne i j (A i j) eq,map_zero,map_zero]

theorem idempotent_transport (A : Matrix n n (MonoidAlgebra R G)) (hA : A*A=A) :
    rankVector A = transport p (rankVector A) := by
  have idem : IsIdempotentElem A := hA
  rw [← rankVector_power,idem.pow_eq (Fact.out : p.Prime).ne_zero]

#print axioms Arxiv.«math.0703548».PrimeCycles.diagonal_power
#print axioms Arxiv.«math.0703548».PrimeCycles.off_diagonal_power
#print axioms Arxiv.«math.0703548».PrimeCycles.rankVector_power
#print axioms Arxiv.«math.0703548».PrimeCycles.idempotent_transport
end Arxiv.«math.0703548».PrimeCycles
