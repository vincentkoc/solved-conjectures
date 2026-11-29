import Green33RepeatedRolle
import Green33TranslatedInterpolation

/-! Integer observations extract a derivative at an interior point of a
translated block, with weights independent of the translation. -/
namespace Green33PolynomialCurvature
open Finset Polynomial Set
open scoped Classical

private theorem real_readout (S:Finset ℕ) (r:ℕ) (size:S.card=r+1) (c:ℕ→ℤ) (D:ℤ)
    (readout:∀ (P:ℤ[X]) (v:ℕ),P.natDegree<S.card →
      ∑ i∈S,c i*P.eval ((v:ℤ)+i)=D*P.coeff (S.card-1)) (v:ℕ) (Q:ℝ[X]) (deg:Q.natDegree≤r) :
    ∑ i∈S,(c i:ℝ)*Q.eval ((v:ℝ)+i)=(D:ℝ)*Q.coeff r := by
  have moments (j:ℕ) (hj:j≤r):
      ∑ i∈S,(c i:ℝ)*((v:ℝ)+i)^j=(D:ℝ)*(if j=r then 1 else 0):=by
    have h:=readout (X^j) v (by rw [natDegree_X_pow,size];omega)
    rw [size,Nat.add_sub_cancel,coeff_X_pow] at h
    simp only [eval_pow,eval_X] at h
    by_cases eq:j=r
    · subst j;simp at h ⊢;exact_mod_cast h
    · simp [eq,Ne.symm eq] at h ⊢;exact_mod_cast h
  calc
    _ = ∑ j∈range (r+1),Q.coeff j*(∑ i∈S,(c i:ℝ)*((v:ℝ)+i)^j) := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [eval_eq_sum_range' (p:=Q) (n:=r+1) (by omega) ((v:ℝ)+i),mul_sum]
      apply sum_congr rfl
      intro j _;ring
    _ = ∑ j∈range (r+1),Q.coeff j*((D:ℝ)*(if j=r then 1 else 0)) := by
      apply sum_congr rfl
      intro j hj;rw [moments j (by simpa using mem_range.mp hj)]
    _ = _ := by simp [mul_ite];ring

/-- For r+1 distinct natural offsets within a window, fixed integer weights
of sum zero give a nonzero fixed multiple of the r-th derivative somewhere
in the window, independent of its translation and of the function. -/
theorem translated_derivative (r L:ℕ) (rp:0<r) (S:Finset ℕ) (size:S.card=r+1) (bounded:∀ i∈S,i≤L) :
    ∃ c:ℕ→ℤ,∃ D:ℤ,D≠0 ∧ (∑ i∈S,c i)=0 ∧ ∀ (v:ℕ) (F:ℕ→ℝ→ℝ),
      (∀ j<r,∀ x∈Set.Icc (v:ℝ) (v+L),HasDerivAt (F j) (F (j+1) x) x) →
      ∃ x∈Set.Icc (v:ℝ) (v+L),(r.factorial:ℝ)*(∑ i∈S,(c i:ℝ)*F 0 ((v:ℝ)+i))=(D:ℝ)*F r x := by
  obtain ⟨c,D,dn,zero,readout⟩:=Green33PolynomialBudgets.translated_weights S (by omega)
  refine ⟨c,D,dn,zero,fun v F der=>?_⟩
  let node (i:ℕ):ℝ:=v+i
  have inj:Set.InjOn node S:=by intro i _ j _ eq;dsimp [node] at eq;exact_mod_cast (add_left_cancel eq)
  let Q:=Lagrange.interpolate S node (fun i=>F 0 (node i))
  have hdeg:Q.degree<(r+1:ℕ):=size ▸ Lagrange.degree_interpolate_lt _ inj
  have qd:Q.natDegree≤r:=by
    rcases eq_or_ne Q 0 with eq|ne
    · simp [eq]
    · exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt ne).mpr hdeg)
  let P (j:ℕ):ℝ[X]:=derivative^[j] Q
  have chain (j:ℕ) (x:ℝ):HasDerivAt (P j).eval ((P (j+1)).eval x) x:=by
    simpa [P,Function.iterate_succ_apply'] using (P j).hasDerivAt x
  let nodes (i:Fin (r+1)):=node (S.orderEmbOfFin size i)
  have strict:StrictMono nodes:=by
    intro i j lt;dsimp [nodes,node];exact add_lt_add_right (by exact_mod_cast (S.orderEmbOfFin size).strictMono lt) _
  have inside (i:Fin (r+1)):nodes i∈Set.Icc (v:ℝ) (v+L):=by
    dsimp [nodes,node]
    have b:=bounded _ (S.orderEmbOfFin_mem size i)
    exact ⟨le_add_of_nonneg_right (Nat.cast_nonneg _),add_le_add_right (by exact_mod_cast b : (((S.orderEmbOfFin size) i:ℕ):ℝ)≤(L:ℝ)) _⟩
  obtain ⟨x,insideX,van⟩:=repeated_rolle r (fun j x=>F j x-(P j).eval x) nodes strict _ _ inside
    (fun i=>sub_eq_zero.mpr (Lagrange.eval_interpolate_at_node (fun a=>F 0 (node a)) inj (S.orderEmbOfFin_mem size i)).symm)
    (fun j hj x hx=>(der j hj x hx).sub (chain j x))
  have deg0:(P r).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_iterate_derivative Q r).trans (by omega))
  have const:(P r).eval x=(r.factorial:ℝ)*Q.coeff r:=by
    conv_lhs => rw [eq_C_of_natDegree_eq_zero deg0,eval_C]
    simp only [P,coeff_iterate_derivative,zero_add,Nat.descFactorial_self,nsmul_eq_mul]
  change F r x-(P r).eval x=0 at van
  have cs:=real_readout S r size c D readout v Q qd
  have id (i:ℕ) (hi:i∈S):Q.eval ((v:ℝ)+i)=F 0 ((v:ℝ)+i):=Lagrange.eval_interpolate_at_node _ inj hi
  rw [sum_congr rfl (fun i hi=>by rw [id i hi])] at cs
  refine ⟨x,insideX,?_⟩
  rw [cs,sub_eq_zero.mp van,const];ring

#print axioms translated_derivative
end Green33PolynomialCurvature
