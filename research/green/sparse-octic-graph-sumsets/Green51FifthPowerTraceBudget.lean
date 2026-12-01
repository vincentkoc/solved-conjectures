import Green51FifthPowerTraceRows

/-! # A degree-sixteen root bound for the fifth-power trace sum -/

open scoped Pointwise

open Finset Polynomial Green51FibreBalance Green51QuarticGraphs
open scoped Classical BigOperators

namespace Green51TwistedGraphs

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

noncomputable def fifthSum (a b : K) : ℤ := ∑ x : K,additive (a*x^5+b*x)

theorem radical_card {a : K} (nz : a≠0) :
    (univ.filter (fun h : K => a^4*h^16+a*h=0)).card ≤ 16 := by
  classical
  let P : K[X] := C (a^4)*X^16+C a*X
  have deg : P.natDegree=16 := by
    dsimp [P]
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · simp [nz]
    · simp [nz]
  have ne : P≠0 := by intro eq;rw [eq,natDegree_zero] at deg;omega
  apply le_trans ?_ deg.le
  apply Polynomial.card_le_degree_of_subset_roots
  intro y mem
  apply (Polynomial.mem_roots ne).mpr
  change P.eval y=0
  simpa only [P,eval_add,eval_mul,eval_pow,eval_X,eval_C] using (mem_filter.mp mem).2

theorem square_by_shift (f : K → ℤ) :
    (∑ x : K,f x)^2=∑ h : K,∑ x : K,f (x+h)*f x := by
  have sh (x : K) : (∑ h : K,f (x+h))=∑ h : K,f h := Equiv.sum_comp (Equiv.addLeft x) f
  rw [sum_comm (s := (univ : Finset K)) (t := (univ : Finset K))]
  simp_rw [←sum_mul,sh,←mul_sum,pow_two]

theorem fifth_square {a : K} (nz : a≠0) (b : K) : (fifthSum a b)^2 ≤ 16*(Fintype.card K:ℤ) := by
  classical
  rw [fifthSum,square_by_shift]
  simp_rw [fifth_row]
  have low (h : K) : additive (a*h^5+b*h) ≤ 1 := by unfold additive sign;split <;> decide
  calc _ ≤ ∑ h : K,if a^4*h^16+a*h=0 then (Fintype.card K:ℤ) else 0 := by
             apply sum_le_sum
             intro h _
             split <;> simp_all [mul_le_of_le_one_left]
       _ = ((univ.filter (fun h : K => a^4*h^16+a*h=0)).card:ℤ)*(Fintype.card K:ℤ) := by
             simp [sum_ite]
       _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast radical_card nz) (by positivity)

theorem uniform_square (a b : K) (neg : fifthSum a b<0) : (fifthSum a b)^2 ≤ 16*(Fintype.card K:ℤ) := by
  by_cases z : a=0
  · subst a
    simp only [fifthSum,zero_mul,zero_add,orthogonal] at neg
    split at neg <;> omega
  · exact fifth_square z b

end Green51TwistedGraphs

#print axioms Green51TwistedGraphs.radical_card
#print axioms Green51TwistedGraphs.square_by_shift
#print axioms Green51TwistedGraphs.fifth_square
#print axioms Green51TwistedGraphs.uniform_square
