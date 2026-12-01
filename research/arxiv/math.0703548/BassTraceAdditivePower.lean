import BassTraceCyclicDerivative

/-! The prime-power map becomes additive after a cyclic trace in characteristic (p). -/

set_option pp.fullNames true

open Finset Polynomial
namespace Arxiv.«math.0703548».PrimeCycles

theorem trace_add_pow {S R : Type*} [Ring S] [CommRing R] {p : ℕ} [CharP R p]
    (hp : p.Prime) (T : S →+ R) (cyc : ∀ a b, T (a*b) = T (b*a)) (a b : S) :
    T ((a+b)^p) = T (a^p) + T (b^p) := by
  classical
  by_cases bz : b=0
  · simp [bz, zero_pow hp.ne_zero]
  let f : S[X] := C a + C b * X
  have deg : f.natDegree = 1 := by
    dsimp [f]
    rw [natDegree_add_eq_right_of_natDegree_lt, natDegree_C_mul_X b bz]
    simp [natDegree_C_mul_X b bz]
  have c0 : f.coeff 0 = a := by simp [f]
  have c1 : f.coeff 1 = b := by simp [f]
  have top : (f^p).coeff p = b^p := by
    have h := coeff_pow_mul_natDegree f p
    simpa [leadingCoeff,deg,c1] using h
  have first : (f^p).coeff 0 = a^p := by
    change constantCoeff (f^p) = a^p
    rw [map_pow]
    exact congrArg (·^p) c0
  let ev : S[X] →+* S := eval₂RingHom' (RingHom.id S) 1 (fun _ => Commute.one_right _)
  have value : (f^p).eval 1 = (a+b)^p := by
    change ev (f^p) = _
    rw [map_pow]
    congr 1
    change f.eval 1 = _
    simp [f, eval_add, eval_mul_X]
  have size : (f^p).natDegree < p+1 := by
    calc
      _ ≤ p*f.natDegree := natDegree_pow_le
      _ < _ := by simp [deg]
  rw [← value, eval_eq_sum_range' size, map_sum, sum_range_succ]
  simp only [one_pow, mul_one, top]
  congr 1
  rw [sum_eq_single 0]
  · rw [first]
  · intro i hi hn
    exact mixed_coeff_vanish hp T cyc f (Nat.pos_of_ne_zero hn) (mem_range.mp hi)
  · simp [hp.pos]

theorem trace_sum_pow {S R ι : Type*} [Ring S] [CommRing R] {p : ℕ} [CharP R p]
    (hp : p.Prime) (T : S →+ R) (cyc : ∀ a b, T (a*b) = T (b*a)) (s : Finset ι) (f : ι → S) :
    T ((∑ i ∈ s, f i)^p) = ∑ i ∈ s, T (f i ^p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow hp.ne_zero]
  | insert i s hi ih => rw [sum_insert hi,sum_insert hi,trace_add_pow hp T cyc,ih]

#print axioms Arxiv.«math.0703548».PrimeCycles.trace_add_pow
#print axioms Arxiv.«math.0703548».PrimeCycles.trace_sum_pow
end Arxiv.«math.0703548».PrimeCycles
