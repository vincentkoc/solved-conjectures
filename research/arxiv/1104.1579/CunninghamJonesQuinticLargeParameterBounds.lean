import CunninghamJonesQuinticRungeRoots
import CunninghamJonesQuinticArithmeticLaws
import CunninghamJonesQuinticResolventData

/-! Effective coefficient bounds for the transformed quintic resolvent. -/
namespace CunninghamChain.QuinticRunge
open Polynomial
noncomputable section

def cutoff : ℤ := 2^1128
private def sumAbs :=
  addCoeffs integerOps (coefficient4.map abs) (addCoeffs integerOps (coefficient3.map abs)
    (addCoeffs integerOps (coefficient2.map abs) (addCoeffs integerOps (coefficient1.map abs) (coefficient0.map abs))))
private def margin := addCoeffs integerOps coefficient5 (addCoeffs integerOps [-7]
    (addCoeffs integerOps (sumAbs.map Neg.neg) (sumAbs.map Neg.neg)))
private def positiveAtCutoff (l : List ℤ) : Bool :=
  match lowerValue cutoff l with
  | none => false
  | some t => decide (0<t)

private theorem positive_from_cutoff (l : List ℤ) {m : ℤ} (big : cutoff ≤ m)
    (h : positiveAtCutoff l=true) : 0<horner id m l := by
  cases e : lowerValue cutoff l with
  | none => simp [positiveAtCutoff,e] at h
  | some a =>
    have lo := lower_value (show 0 ≤ cutoff by decide +kernel) big l e
    simp only [positiveAtCutoff,e,decide_eq_true_eq] at h
    exact h.trans_le lo

private theorem margin_positive : positiveAtCutoff margin=true := by decide +kernel
private theorem constant_negative : positiveAtCutoff (coefficient0.map Neg.neg)=true := by decide +kernel

def transformedPoly (m : ℤ) : ℤ[X] :=
  six (horner id m coefficient5) (horner id m coefficient4) (horner id m coefficient3)
    (horner id m coefficient2) (horner id m coefficient1) (horner id m coefficient0)

theorem transformed_irreducible {m : ℤ} (big : cutoff ≤ m) :
    Irreducible ((transformedPoly m).map (Int.castRingHom ℚ)) := by
  have hp : 0 ≤ m := (show 0 ≤ cutoff by decide +kernel).trans big
  have h := positive_from_cutoff margin big margin_positive
  have neg := positive_from_cutoff (coefficient0.map Neg.neg) big constant_negative
  rw [horner_neg] at neg
  have small := abs_horner coefficient0 hp
  have s₁ := abs_horner coefficient1 hp
  have s₂ := abs_horner coefficient2 hp
  have s₃ := abs_horner coefficient3 hp
  have s₄ := abs_horner coefficient4 hp
  simp only [margin,integer_add,horner_neg,sumAbs] at h
  rw [show horner id m [-7]= -7 by simp [horner]] at h
  have a := le_abs_self (horner id m coefficient5)
  apply sextic_irreducible (by omega)
  · omega
  · have p := abs_nonneg (horner id m coefficient0)
    have p₁ := abs_nonneg (horner id m coefficient1)
    have p₂ := abs_nonneg (horner id m coefficient2)
    have p₃ := abs_nonneg (horner id m coefficient3)
    have p₄ := abs_nonneg (horner id m coefficient4)
    omega

#print axioms transformed_irreducible
end
end CunninghamChain.QuinticRunge
