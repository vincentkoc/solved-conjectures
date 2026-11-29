import Green33SquareGapFactors
import Green33GapPrimeUnits
import Green33ReflectionRigidity

/-! Convert a constant rational polynomial residual to a single integer
and combine the finitely many possible signed deficits. -/
namespace Green33PolynomialRigidity
open Finset Polynomial Green33PolynomialBudgets Green33AbelianDefect Green33ReflectionRigidity
open scoped Classical

theorem constant_residual_grid (A:ℕ[X]) (F:ℚ[X])
    (zero:(A.map (Nat.castRingHom ℚ)-F^2).natDegree=0) (d:ℕ) (P:ℤ[X])
    (grid:∀ n:ℕ,((P.eval (n:ℤ):ℤ):ℚ)=(d:ℚ)*F.eval (n:ℚ)) :
    ∃ t:ℤ,∀ n:ℕ,(d:ℤ)^2*(A.eval n:ℕ)-(P.eval (n:ℤ))^2=t := by
  let R:=A.map (Nat.castRingHom ℚ)-F^2
  have c:R=C (R.coeff 0):=eq_C_of_natDegree_le_zero zero.le
  have ev (n:ℕ):((A.eval n:ℕ):ℚ)-(F.eval (n:ℚ))^2=R.coeff 0:=by
    have h:=congrArg (fun Q:ℚ[X]=>Q.eval (n:ℚ)) c
    have a:(A.map (Nat.castRingHom ℚ)).eval (n:ℚ)=(A.eval n:ℕ):=A.eval_map_apply (Nat.castRingHom ℚ) n
    simpa only [R,eval_sub,eval_pow,eval_C,a] using h
  refine ⟨(d:ℤ)^2*(A.eval 0:ℕ)-(P.eval 0)^2,fun n=>?_⟩
  have eq:(d:ℚ)^2*(A.eval n:ℕ)-((P.eval (n:ℤ):ℤ):ℚ)^2=(d:ℚ)^2*(A.eval 0:ℕ)-((P.eval (0:ℤ):ℤ):ℚ)^2:=by
    rw [grid,show (0:ℤ)=((0:ℕ):ℤ) from rfl,grid]
    linear_combination (d:ℚ)^2*(ev n-ev 0)
  exact_mod_cast eq

theorem sparse_from_signed_gaps (A:ℕ[X]) (H:ℕ) (each:∀ j∈range (H+3),Sparse (gapHit A H j)) :
    zeroDensity (fun H n=>occurs H (A.eval n)) H := by
  apply (sparse_union (range (H+3)) (gapHit A H) each).eventually_mono (F:=fun n=>occurs H (A.eval n))
  refine .of_forall (fun n ⟨q,w⟩=>?_)
  obtain ⟨G,g,f,d,X,full,size,order,lo⟩:=w
  have ub:=order_bound X full
  rw [size,order] at ub
  let j:=(A.eval n)^2+2-2*q
  exact ⟨j,mem_range.mpr (by dsimp [j];omega),q,⟨G,g,f,d,X,full,size,order,lo⟩,by dsimp [j];omega⟩

#print axioms constant_residual_grid
#print axioms sparse_from_signed_gaps
end Green33PolynomialRigidity
