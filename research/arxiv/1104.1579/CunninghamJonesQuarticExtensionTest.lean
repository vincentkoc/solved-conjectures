import CunninghamJonesQuarticResolvent

/-! A quartic without linear roots can split as two quadratics only if its cubic resolvent has a root. -/
namespace CunninghamChain.QuarticGalois
open Polynomial
noncomputable section
variable {E : Type*} [Field E]

private lemma quadratic_shape {A : E[X]} (hm : A.Monic) (hd : A.natDegree=2) :
    A=X^2+C (A.coeff 1)*X+C (A.coeff 0) := by
  have lc : A.coeff 2=1 := hd ▸ hm.coeff_natDegree
  calc A = _ := A.as_sum_range_C_mul_X_pow
       _ = _ := by rw [hd];simp [Finset.sum_range_succ,lc];ring

private lemma root_from_two_quadratics {a b c e m : E}
    (h : (X^2+C a*X+C b)*(X^2+C c*X+C e)=quartic m) : (resolvent m).eval (b+e)=0 := by
  have poly : X^4+C (a+c)*X^3+C (b+a*c+e)*X^2+C (a*e+b*c)*X+C (b*e)=quartic m := by
    rw [←h];simp only [map_add,map_mul];ring
  have h₃ := congrArg (fun f : E[X] => f.coeff 3) poly
  have h₂ := congrArg (fun f : E[X] => f.coeff 2) poly
  have h₁ := congrArg (fun f : E[X] => f.coeff 1) poly
  have h₀ := congrArg (fun f : E[X] => f.coeff 0) poly
  simp only [quartic,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at h₃ h₂ h₁ h₀
  norm_num at h₃ h₂ h₁ h₀
  have id : (b+e)^3-(b+a*c+e)*(b+e)^2+((a+c)*(a*e+b*c)-4*(b*e))*(b+e)+
      (4*(b+a*c+e)*(b*e)-(a+c)^2*(b*e)-(a*e+b*c)^2)=0 := by ring
  rw [h₃,h₂,h₁,h₀] at id
  simp only [resolvent,eval_add,eval_sub,eval_pow,eval_X,eval_mul,eval_C]
  linear_combination id

theorem irreducible_quartic_test {P : E[X]} (mon : P.Monic) (deg : P.natDegree=4)
    (four : ∀ x, P.eval x≠0)
    (pairs : ∀ a b c d : E, (X^2+C a*X+C b)*(X^2+C c*X+C d)≠P) : Irreducible P := by
  apply mon.irreducible_iff_natDegree.mpr
  refine ⟨fun eq => by rw [eq,natDegree_one] at deg;omega,?_⟩
  intro A B ha hb eq
  have sum : A.natDegree+B.natDegree=4 := by
    rw [←natDegree_mul ha.ne_zero hb.ne_zero,eq,deg]
  have no_one (A Q : E[X]) (hm : A.Monic) (pr : A*Q=P) (one : A.natDegree=1) : False := by
    apply four (-A.coeff 0)
    rw [←pr,eval_mul,hm.eq_X_add_C one]
    simp
  by_contra! both
  have a1 : A.natDegree≠1 := no_one _ _ ha eq
  have b1 : B.natDegree≠1 := no_one _ _ hb ((mul_comm B A).trans eq)
  have a2 : A.natDegree=2 := by omega
  have b2 : B.natDegree=2 := by omega
  have pol := congrArg₂ (·*·) (quadratic_shape ha a2) (quadratic_shape hb b2)
  exact pairs _ _ _ _ (pol.symm.trans eq)

theorem irreducible_of_no_roots {m : E} (four : ∀ x, (quartic m).eval x≠0)
    (three : ∀ x, (resolvent m).eval x≠0) : Irreducible (quartic m) := by
  apply irreducible_quartic_test (quartic_shape m).1 (quartic_shape m).2 four
  exact fun _ _ _ _ h => three _ (root_from_two_quadratics h)

#print axioms irreducible_quartic_test
#print axioms irreducible_of_no_roots
end
end CunninghamChain.QuarticGalois
