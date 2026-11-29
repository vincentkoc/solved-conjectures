import Erdos722SlopeProfileMultiplicity
import Erdos722ThreeColourEditBudget

/-! # Row ranks and least edit costs from quotient-axis dimensions -/
namespace Erdos722.SlopeCensus
open Module Finset ThreeColourRows
noncomputable section

variable {X : Type*} [AddCommGroup X] [Module F X] [Finite X]

theorem lift_rank (K : Submodule F X) (S : Submodule F (X ⧸ K)) :
    finrank F ↥(S.comap K.mkQ)=finrank F S+finrank F K := by
  let U := S.comap K.mkQ
  have inc : K≤U := K.le_comap_mkQ _
  have rank := LinearMap.finrank_range_add_finrank_ker (K.mkQ.comp U.subtype)
  rw [LinearMap.range_comp,Submodule.range_subtype,show U.map K.mkQ=S from
    Submodule.map_comap_eq_self (by rw [K.range_mkQ];exact le_top),
    LinearMap.ker_comp,K.ker_mkQ,(Submodule.comapSubtypeEquivOfLe inc).finrank_eq] at rank
  exact rank.symm

def rankKey (q : Key) := let (k,a,b,c,_) := q;2*k+a+b+c

def costKey (q : Key) :=
  let (k,a,b,c,_) := q
  if k=0 then (a+1)/2+(b+1)/2+(c+1)/2 else (2*k+a+b+c+1)/2

theorem profile_geometry {d : ℕ} (z : Coordinates d) :
    finrank F ((allRows d z).1)=rankKey (key z) ∧ rowCost (allRows d z).1=costKey (key z) := by
  let K := z.1
  let t := z.2
  let W := (liftedRows K t).1
  have ax := axes_of_lifts K t
  have a0 : firstSpace W=t.1.1.comap K.mkQ := ax.1
  have a1 : secondSpace W=t.1.2.1.comap K.mkQ := ax.2.1
  have a2 : diagonalSpace W=t.1.2.2.comap K.mkQ := ax.2.2
  have cm : common W=K := (liftedRows K t).2.2
  have rank := axes_rank (liftedRows K t).2.1
  change finrank F W+dim (common W)=_ at rank
  rw [cm,Fin.sum_univ_three] at rank
  change finrank F W+dim K=dim (firstSpace W)+dim (secondSpace W)+dim (diagonalSpace W) at rank
  have r0 : dim (firstSpace W)=finrank F t.1.1+dim K := by rw [a0];exact lift_rank K _
  have r1 : dim (secondSpace W)=finrank F t.1.2.1+dim K := by rw [a1];exact lift_rank K _
  have r2 : dim (diagonalSpace W)=finrank F t.1.2.2+dim K := by rw [a2];exact lift_rank K _
  rw [r0,r1,r2] at rank
  have r : finrank F W=2*dim K+finrank F t.1.1+finrank F t.1.2.1+finrank F t.1.2.2 := by omega
  refine ⟨r,?_⟩
  change rowCost W=costKey (key z)
  rw [rowCost,cm,Fin.sum_univ_three]
  change (if K=⊥ then (dim (firstSpace W)+1)/2+(dim (secondSpace W)+1)/2+(dim (diagonalSpace W)+1)/2
    else (finrank F W+1)/2)=(if dim K=0 then (finrank F t.1.1+1)/2+(finrank F t.1.2.1+1)/2+(finrank F t.1.2.2+1)/2
    else (2*dim K+finrank F t.1.1+finrank F t.1.2.1+finrank F t.1.2.2+1)/2)
  rw [r,r0,r1,r2]
  by_cases zero : K=⊥
  · have eq : dim K=0 := Submodule.finrank_eq_zero.mpr zero
    simp only [if_pos zero,eq,if_true,add_zero]
  · have nz : dim K≠0 := fun eq => zero (Submodule.finrank_eq_zero.mp eq)
    rw [if_neg zero,if_neg nz]

#print axioms lift_rank
#print axioms profile_geometry
end
end Erdos722.SlopeCensus
