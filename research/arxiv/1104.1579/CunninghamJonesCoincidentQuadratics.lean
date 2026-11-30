import CunninghamJonesShiftedParameterBank
import CunninghamJonesProductDegreeUpper
import CunninghamJonesCompositumDegree

/-! The first and seventh exponents already give the same quadratic splitting field. -/
namespace CunninghamChain.JonesJointFields
open Polynomial JonesMonodromy
noncomputable section

def firstQuadratic : ℚ[X] := X^2+X+C 2
def seventhQuadratic : ℚ[X] := X^2+X+C 86

theorem first_seventh_change :
    seventhQuadratic.comp (C 7*X+C 3)=C 49*firstQuadratic := by
  simp only [seventhQuadratic,firstQuadratic,add_comp,pow_comp,X_comp,ofNat_comp,Polynomial.C_ofNat]
  ring

theorem two_shifted_quadratics :
    (jonesSumPolynomial (jonesConstant 1) 2).map (Int.castRingHom ℚ)=firstQuadratic ∧
    (jonesSumPolynomial (jonesConstant 7) 2).map (Int.castRingHom ℚ)=seventhQuadratic := by
  constructor <;> rw [jones_map_as_geom] <;>
    norm_num [jonesConstant,geom,Finset.sum_range_succ,firstQuadratic,seventhQuadratic] <;> ring

theorem first_seventh_common_degree : Module.finrank ℚ (firstQuadratic*seventhQuadratic).SplittingField=2 := by
  let f := firstQuadratic
  let g := seventhQuadratic
  let E := f.SplittingField
  let j := algebraMap ℚ E
  have df : f.natDegree=2 := by
    change (X^2+X+C (2:ℚ)).natDegree=2
    rw [natDegree_add_C,natDegree_add_eq_left_of_natDegree_lt (by simp),natDegree_X_pow]
  have dg : g.natDegree=2 := by
    change (X^2+X+C (86:ℚ)).natDegree=2
    rw [natDegree_add_C,natDegree_add_eq_left_of_natDegree_lt (by simp),natDegree_X_pow]
  have fn : f≠0 := fun e => by rw [e,natDegree_zero] at df;omega
  have gn : g≠0 := fun e => by rw [e,natDegree_zero] at dg;omega
  have bound := rank_le_factorial f
  rw [df] at bound
  have no : ¬f.Splits := by
    intro sp
    obtain ⟨x,root⟩ := sp.exists_eval_eq_zero (ne_of_gt (natDegree_pos_iff_degree_pos.mp (by omega)))
    simp only [f,firstQuadratic,eval_add,eval_pow,eval_X,eval_C] at root
    nlinarith [sq_nonneg (2*x+1)]
  have lower : 1<Module.finrank ℚ E := by
    by_contra! small
    have pos : 0<Module.finrank ℚ E := Module.finrank_pos
    have bij := Algebra.finrank_eq_one_iff_bijective_algebraMap.mp (show Module.finrank ℚ E=1 by omega)
    exact no (Splits.of_splits_map_of_injective bij.1 (SplittingField.splits f) (fun x _ => bij.2 x))
  have dg1 : ((C 7*X+C 3 : E[X])).natDegree=1 := by
    rw [natDegree_add_C,natDegree_C_mul (by norm_num : (7:E)≠0),natDegree_X]
  have scaled := congrArg (Polynomial.map j) first_seventh_change
  change (g.comp (C 7*X+C 3)).map j=(C 49*f).map j at scaled
  have eq : (g.map j).comp (7*X+3) = 49*(f.map j) := by
    simpa only [map_comp,Polynomial.C_ofNat,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_X,
      Polynomial.map_ofNat] using scaled
  have sp : (g.map j).Splits := by
    apply (splits_iff_comp_splits_of_natDegree_eq_one dg1).mpr
    rw [Polynomial.C_ofNat,Polynomial.C_ofNat,eq]
    exact (show (49:E[X]).Splits by simpa only [Polynomial.C_ofNat] using (Splits.C (49:E))).mul (SplittingField.splits f)
  let : Fact (g.map j).Splits := ⟨sp⟩
  have rankOne : Module.finrank E (g.map j).SplittingField=1 := (splitting_rank_eq_card _).trans Nat.card_unique
  have ranks := @two_stage_splitting_degree ℚ _ f g fn gn f.SplittingField _ _ (Polynomial.IsSplittingField.splittingField f)
  rw [rankOne,mul_one] at ranks
  change Module.finrank ℚ (f*g).SplittingField=2
  rw [←ranks]
  norm_num [Nat.factorial] at bound
  change 1<Module.finrank ℚ f.SplittingField at lower
  omega

#print axioms two_shifted_quadratics
#print axioms first_seventh_common_degree
end
end CunninghamChain.JonesJointFields
