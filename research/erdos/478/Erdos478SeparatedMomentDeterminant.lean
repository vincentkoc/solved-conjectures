import Erdos478SparseRowCofactors

/-! Every nonzero row of endpoint weights contributes one independent moment direction. -/
namespace Erdos478.SparseCoordinates
open Finset Matrix QuadraticPencils
noncomputable section

theorem separated_moment_det {K : Type*} [Field K] [Algebra ℚ K]
    {s t d : ℕ} (e : Fin t → ℕ) (inj : Function.Injective e) (pos : ∀ i,0<e i)
    (small : ∀ i,e i≤d) (a : Fin t → Fin s → ℤ) (row : ∀ i,a i≠0)
    (x : Fin t → Fin s → K) (E : Fin t → Fin s → IntermediateField ℚ K)
    (before : ∀ i j,i<j → ∀ l m,x i l∈E j m)
    (within : ∀ i l m,l<m → x i l∈E i m)
    (degree : ∀ i l,d<(minpoly (E i l) (x i l)).natDegree) :
    (momentMatrix e a x).det≠0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    let M := momentMatrix e a x
    let top := Fin.last t
    have minor : (M.submatrix Fin.castSucc Fin.castSucc).det≠0 :=
      ih (fun j => e j.castSucc) (inj.comp (Fin.castSucc_injective t))
        (fun j => pos _) (fun j => small _) (fun i => a i.castSucc) (fun i => row _)
        (fun i => x i.castSucc) (fun i => E i.castSucc)
        (fun i j h => before _ _ (Fin.castSucc_lt_castSucc_iff.mpr h))
        (fun i => within _) (fun i => degree _)
    let c := lastCofactor M
    have nonzero : c≠0 := fun h => lastCofactor_last_ne M minor (congrFun h top)
    have entry (i : Fin t) (j : Fin (t+1)) (l : Fin s) : M i.castSucc j∈E top l := by
      change (∑ m,(a i.castSucc m:K)*(x i.castSucc m)^(e j))∈E top l
      exact (E top l).sum_mem fun m _ => (E top l).mul_mem ((E top l).intCast_mem _)
        (pow_mem (before _ _ (Fin.castSucc_lt_last i) m l) _)
    have coeff (l : Fin s) (j : Fin (t+1)) : c j∈E top l :=
      (E top l).mul_mem (pow_mem ((E top l).neg_mem (E top l).one_mem) _)
        (matrix_det_mem (E top l) _ fun i h => entry i (j.succAbove h) l)
    have li := sparse_integer_row_ne_zero (x top) (E top) (within top) (degree top)
      e inj pos small c coeff nonzero
    change M.det≠0
    rw [det_last_mulVec M,moment_mulVec]
    exact li (a top) (row top)

#print axioms separated_moment_det
end
end Erdos478.SparseCoordinates
