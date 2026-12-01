import CunninghamJonesTameCyclotomicBlocks
import CunninghamJonesTameResidueNorm
import CunninghamJonesTameCoefficientScale

/-! Norms in an odd dyadic cyclotomic field already occur in the base field. -/
namespace CunninghamChain.JonesFactorCounting.TameFields
open Polynomial IntermediateField
open scoped Classical
noncomputable section

theorem scalar_norm {e : ℕ} (odd : Odd e) {z : Dyadic} (prim : IsPrimitiveRoot z e)
    (b : ℚ_[2]⟮z⟯) (bn : b≠0) : ∃ c : ℚ_[2], c≠0 ∧ ‖(b:Dyadic)‖=‖c‖ := by
  obtain ⟨A,am,aq,irr,_⟩ := cyclotomic_residue odd prim
  have zi := Algebra.IsIntegral.isIntegral (R:=ℚ_[2]) z
  obtain ⟨P,dp,eq⟩ := (adjoin.powerBasis zi).exists_eq_aeval b
  have beq : (b:Dyadic)=aeval z P := by
    simpa only [adjoin.powerBasis_gen,AdjoinSimple.coe_aeval_gen_apply] using
      congrArg (fun v : ℚ_[2]⟮z⟯ => (v:Dyadic)) eq
  have pn : P≠0 := by
    intro zero
    rw [zero,map_zero] at eq
    exact bn eq
  obtain ⟨c,cn,R,orig,rn,rd⟩ := scaled_coefficients pn
  have da : A.natDegree=(minpoly ℚ_[2] z).natDegree := by rw [←aq,am.natDegree_map]
  have lt : R.natDegree<A.natDegree := by
    rw [rd,da]
    exact dp
  have root : evalAt z A=0 := by
    change eval₂ closureMap z A=0
    rw [←eval_map,closureMap,←Polynomial.map_map,aq,eval_map_algebraMap,minpoly.aeval]
  have u := residue_norm am irr rn lt (root_unit_norm odd.pos prim.pow_eq_one).le root
  have f : aeval z (R.map embedTwo)=evalAt z R := by
    change eval₂ (algebraMap ℚ_[2] Dyadic) z (R.map embedTwo)=eval₂ closureMap z R
    rw [eval₂_map]
    rfl
  refine ⟨c,cn,?_⟩
  rw [beq,orig,map_mul,aeval_C,f,norm_mul,u,mul_one]
  exact PadicAlgCl.norm_extends 2 c

#print axioms scalar_norm
end
end CunninghamChain.JonesFactorCounting.TameFields
