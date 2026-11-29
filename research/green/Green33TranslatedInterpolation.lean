import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic

/-! Integral interpolation weights on translated sets of nodes. -/
namespace Green33PolynomialBudgets
open Finset Polynomial
open scoped Classical

/-- Integer weights read the highest coefficient from any translation of
the same nodes. The multiplier and all weights are independent of the translation. -/
theorem translated_weights (S:Finset ℕ) (sc:1<S.card) :
    ∃ c:ℕ→ℤ,∃ D:ℤ,D≠0 ∧ (∑ i∈S,c i)=0 ∧ ∀ (P:ℤ[X]) (v:ℕ),P.natDegree<S.card →
      ∑ i∈S,c i*P.eval ((v:ℤ)+i)=D*P.coeff (S.card-1) := by
  classical
  let d (i:ℕ):ℤ:=∏ j∈S.erase i,((i:ℤ)-j)
  let D:ℤ:=∏ i∈S,d i
  let c (i:ℕ):ℤ:=∏ j∈S.erase i,d j
  have dn (i:ℕ):d i≠0:=by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact sub_ne_zero.mpr (by exact_mod_cast (mem_erase.mp hj).1.symm)
  have nz:D≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>dn i
  have cd (i:ℕ) (hi:i∈S):d i*c i=D:=mul_prod_erase _ _ hi
  have readout (P:ℤ[X]) (v:ℕ) (deg:P.natDegree<S.card) :
      ∑ i∈S,c i*P.eval ((v:ℤ)+i)=D*P.coeff (S.card-1) := by
    let f:ℤ→+*ℚ:=Int.castRingHom ℚ
    let node (i:ℕ):ℚ:=(v:ℚ)+i
    have inj:Set.InjOn node S:=by
      intro i _ j _ eq
      exact_mod_cast (add_left_cancel eq : (i:ℚ)=j)
    have bound:(P.map f).degree<(S.card:WithBot ℕ):=by
      apply (P.map f).degree_le_natDegree.trans_lt
      exact_mod_cast (natDegree_map_le.trans_lt deg)
    have eq:=Lagrange.coeff_eq_sum (s:=S) (v:=node) inj (P:=P.map f) bound
    have den (i:ℕ):(∏ j∈S.erase i,(node i-node j))=(d i:ℚ):=by
      dsimp [node,d];push_cast;congr 1;ext j;ring
    have val (i:ℕ):(P.map f).eval (node i)=((P.eval ((v:ℤ)+i):ℤ):ℚ):=by
      rw [eval_map]
      have loc:node i=f ((v:ℤ)+i):=by simp [node,f]
      rw [loc,eval₂_at_apply];rfl
    simp only [den,val,coeff_map] at eq
    have hr:(D:ℚ)*((P.coeff (S.card-1):ℤ):ℚ)=∑ i∈S,(c i:ℚ)*((P.eval ((v:ℤ)+i):ℤ):ℚ):=by
      change (D:ℚ)*f (P.coeff (S.card-1))=_
      rw [eq,mul_sum]
      apply sum_congr rfl
      intro i hi
      have rel: (d i:ℚ)*(c i:ℚ)=(D:ℚ):=by exact_mod_cast cd i hi
      rw [←rel]
      field_simp [show (d i:ℚ)≠0 by exact_mod_cast dn i]
    exact_mod_cast hr.symm
  refine ⟨c,D,nz,?_,readout⟩
  have eq:=readout 1 0 (by rw [natDegree_one];omega)
  simpa [coeff_one,show S.card-1≠0 by omega] using eq

#print axioms translated_weights
end Green33PolynomialBudgets
