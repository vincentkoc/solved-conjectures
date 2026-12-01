import CunninghamJonesQuinticArithmeticLaws
import CunninghamJonesQuinticResolventData

/-! Reduction of the characteristic polynomial of the integral transform
modulo the sextic. The coefficient computation takes place over ℤ[m]. -/
namespace CunninghamChain.QuinticRunge

abbrev baseOps := polyOps integerOps none
abbrev baseValue {K : Type*} [CommRing K] (m : K) := horner (fun z : ℤ => (z:K)) m
def rRelation := (resolventData.take 6).map (List.map Neg.neg)
abbrev residueOps := polyOps baseOps (some rRelation)
def mInSextic : List (List ℤ) := [variableRep integerOps]
def yInSextic := variableRep baseOps
def transformedResidue := atTwo residueOps mInSextic yInSextic transformData

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
theorem transform_remainder : residueOps.zeroTest
    (atTwo residueOps mInSextic transformedResidue normData)=true := by decide +kernel

theorem norm_identity {K : Type*} [CommRing K] (m y : K)
    (root : horner (baseValue m) y resolventData=0) :
    horner (baseValue m) (horner (baseValue m) y transformData) normData=0 := by
  let vb := baseValue m
  have eb : Evaluation baseOps vb := poly_evaluation (integer_evaluation K) m none trivial
  have rel : Satisfies vb y (some rRelation) := by
    change y^6=horner vb y rRelation
    simp [vb,baseValue,rRelation,resolventData,horner] at root ⊢
    linear_combination root
  have es := poly_evaluation eb y (some rRelation) rel
  have h := es.zero _ transform_remainder
  have vm : horner vb y mInSextic=m := (constant_value ..).trans (variable_value (integer_evaluation K) m)
  have vy : horner vb y yInSextic=y := variable_value eb y
  simpa only [transformedResidue,eval_two es,vm,vy] using h

#print axioms transform_remainder
#print axioms norm_identity
end CunninghamChain.QuinticRunge
