import Erdos722ParityQuadraticResidues
import Erdos722SubgroupParityWeights

/-! # Rational box sums for the two limiting profile laws -/

namespace Erdos722.SlopeLimit
open Finset Real
noncomputable section

def correction (e : ℕ) := if e%2=0 then (1:ℝ) else powTwo (-(3/4:ℝ))

def summand (e u v w : ℕ) := limitWeight e (0,0,u,v,w)

theorem subtract_quarters (u v w : ℕ) :
    -(axisLoss u v w/4) = -((gapQuad u v w/4:ℕ):ℝ) - ((gapQuad u v w%4:ℕ):ℝ)/4 := by
  have identity : gapQuad u v w%4+4*(gapQuad u v w/4)=gapQuad u v w := Nat.mod_add_div ..
  have eq := congrArg (fun n : ℕ => (n:ℝ)) identity
  push_cast at eq
  rw [←gapQuad_cast]
  linarith

theorem summand_rat (e u v w : ℕ) :
    summand e u v w=correction e*(if (u+v+w)%2=e%2 then (ratTerm u v w:ℚ) else 0 : ℚ) := by
  by_cases p : (u+v+w)%2=e%2
  · simp only [summand,limitWeight,true_and,p,if_true,ratTerm,Rat.cast_div,Rat.cast_one,
      Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,cast_phiRat]
    rw [subtract_quarters,sub_eq_add_neg,powTwo_add,powTwo_neg_nat,gapQuad_mod,p]
    by_cases ev : e%2=0
    · simp [ev,correction,powTwo]
      ring
    · simp only [ev,if_false,correction,Nat.cast_ofNat]
      ring
  · simp [summand,limitWeight,p]

theorem summand_box (e m : ℕ) :
    (∑ u∈range m, ∑ v∈range m, ∑ w∈range m, summand e u v w)=correction e*(boxTerm e m:ℚ) := by
  simp only [summand_rat,boxTerm,addTerms_sum,Rat.cast_sum,Finset.mul_sum]

#print axioms summand_box
end
end Erdos722.SlopeLimit