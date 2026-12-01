import Green51PolarCharacterEstimate
import Green51PolarEvaluatedRow

/-! # Bounding a character sum by the roots of its trace-rotated polarization -/

open scoped Pointwise

open Finset Fintype Green51ReciprocalCubes Green51FibreBalance Green51QuarticGraphs MvPolynomial
open scoped Classical BigOperators

namespace Green51ReducedTrace

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [DecidableEq K] {s : ℕ}

theorem row_square (f : K → ℤ) (P : MvPolynomial (Fin s) K) (L : ℕ)
    (rows : ∀ (h : Fin s → K) (z x : K),cubeProduct f (s+1) (Fin.cons z h) x =
      additive ((eval h P)*z^(2^L))) (h : Fin s → K) :
    (∑ x : K,cubeProduct f s h x)^2 =
      (Fintype.card K:ℤ)*(if eval h P = 0 then (Fintype.card K:ℤ) else 0) := by
  classical
  have phase : (∑ z : K,additive ((eval h P)*z^(2^L))) =
      if eval h P = 0 then (Fintype.card K:ℤ) else 0 := by
    calc _ = ∑ y : K,additive ((eval h P)*y) := (iterateFrobeniusEquiv K 2 L).toEquiv.sum_comp _
         _ = _ := by
           have val := orthogonal (eval h P)
           by_cases eq : eval h P = 0 <;> simpa [eq] using val
  calc _ = ∑ z : K,∑ x : K,cubeProduct f (s+1) (Fin.cons z h) x := by
             simpa only [cubeProduct,Fin.tail_cons,Fin.cons_zero] using (sum_translates (cubeProduct f s h)).symm
       _ = ∑ z : K,(Fintype.card K:ℤ)*additive ((eval h P)*z^(2^L)) := by simp [rows]
       _ = _ := by rw [←mul_sum,phase]

theorem rotated_bound (f : K → ℤ) (P : MvPolynomial (Fin s) K) (ne : P ≠ 0) (L : ℕ)
    (rows : ∀ (h : Fin s → K) (z x : K),cubeProduct f (s+1) (Fin.cons z h) x =
      additive ((eval h P)*z^(2^L))) :
    |((∑ x : K,f x : ℤ):ℝ)/(Fintype.card K:ℝ)|^(2^(s+1)) ≤ (P.totalDegree:ℝ)/(Fintype.card K:ℝ) := by
  classical
  apply polar_bound f P ne
  · intro h nonzero
    have sq := row_square f P L rows h
    simp [nonzero] at sq
    exact sq
  · intro h
    have raw : (∑ x : K,cubeProduct f s h x)^2 ≤ (Fintype.card K:ℤ)^2 := by
      rw [row_square f P L rows h]
      split_ifs <;> simp [pow_two] <;> positivity
    simpa only [abs_of_nonneg (Int.natCast_nonneg _)] using (sq_le_sq.mp raw)

end Green51ReducedTrace

#print axioms Green51ReducedTrace.row_square
#print axioms Green51ReducedTrace.rotated_bound
