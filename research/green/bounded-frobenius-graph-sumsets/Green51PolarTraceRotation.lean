import Green51FifthPowerTraceRows

/-! # Trace rotation and simultaneous orthogonality for a linearized polynomial -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs
open scoped Classical BigOperators

namespace Green51ReducedTrace

variable {K I : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

theorem trace_power (x : K) (j : ℕ) : Algebra.trace F K (x^(2^j)) = Algebra.trace F K x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_mul, (Green51GoldForms.absolute_trace_test (K := K)).1, ih]

theorem rotate (c x : K) {i L : ℕ} (le : i ≤ L) :
    Algebra.trace F K (c*x^(2^i)) = Algebra.trace F K ((c^(2^(L-i)))*x^(2^L)) := by
  calc _ = Algebra.trace F K ((c*x^(2^i))^(2^(L-i))) := (trace_power ..).symm
       _ = _ := by rw [mul_pow,←pow_mul,←pow_add,Nat.add_sub_of_le le]

theorem trace_sum (s : Finset I) (c : I → K) (j : I → ℕ) {L : ℕ} (le : ∀ i ∈ s,j i ≤ L)
    (x : K) : Algebra.trace F K (∑ i∈s,c i*x^(2^(j i))) =
      Algebra.trace F K ((∑ i∈s,(c i)^(2^(L-j i)))*x^(2^L)) := by
  rw [sum_mul,map_sum,map_sum]
  exact sum_congr rfl (fun i hi => rotate (c i) x (le i hi))

theorem row_sum (s : Finset I) (c : I → K) (j : I → ℕ) {L : ℕ}
    (le : ∀ i ∈ s,j i ≤ L) (b : K) :
    (∑ x : K,additive (b+∑ i∈s,c i*x^(2^(j i)))) =
      additive b*(if (∑ i∈s,(c i)^(2^(L-j i))) = 0 then (Fintype.card K : ℤ) else 0) := by
  classical
  let a := ∑ i∈s,(c i)^(2^(L-j i))
  have perm (f : K → ℤ) (k : ℕ) : (∑ x : K,f (x^(2^k))) = ∑ x : K,f x := by
    induction k generalizing f with
    | zero => simp
    | succ k ih =>
      simp_rw [pow_succ (2:ℕ) k,pow_mul]
      exact (ih (fun x => f (x^2))).trans (Equiv.sum_comp (frobeniusEquiv K 2).toEquiv f)
  simp_rw [additive_sum,←mul_sum]
  congr 1
  calc _ = ∑ x : K,additive (a*x^(2^L)) := by
             exact sum_congr rfl (fun x _ => congrArg sign (trace_sum s c j le x))
       _ = ∑ x : K,additive (a*x) := perm (fun x => additive (a*x)) L
       _ = _ := orthogonal _

end Green51ReducedTrace

#print axioms Green51ReducedTrace.trace_power
#print axioms Green51ReducedTrace.rotate
#print axioms Green51ReducedTrace.trace_sum
#print axioms Green51ReducedTrace.row_sum
