import Erdos722SymmetricClassSandwich

/-! # Finite exceptional class counts for the unique-involution law -/
namespace Erdos722.PathTransport
open Finset QuadCompletion QuadSwitch FourPoint BinaryFlats
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec

/-- A cubic-in-base-order exponent suppresses all symmetric classes outside
the specified involution type, even after summing over all ordered shifts. -/
theorem other_symmetric_bound {q : ℕ} (hq : 2≤q) :
    let n := 2^(q+1)
    let b := (symmetricClasses q hq).card
    let a := (involutionClasses q hq).card
    2^(blockNumber n/32)*((b-a)*4^n)≤2*(16^n+2*4^n)*planeMass q := by
  let n := 2^(q+1)
  let G := 4^n
  let K := 2^(blockNumber n/32)
  let a := (involutionClasses q hq).card
  let b := (symmetricClasses q hq).card
  let M := pathArray (q+1) (by omega : 3≤q+1)
  let H := hyperplaneTerm q
  let P := planeMass q
  have sandwich := class_sandwich hq
  change 2*H≤a*G+2*(pairMass M+offPlaneMass q M) ∧ b*G≤2*(H+lowerTerms q) at sandwich
  have e : (b-a)*G≤2*(pairMass M+offPlaneMass q M+lowerTerms q) := by rw [Nat.sub_mul];omega
  have scaled := Nat.mul_le_mul_left K e
  have hp := joint_mass_total hq M
  have ho := off_plane_bound hq M
  have hl := lower_terms_bound hq
  change K*pairMass M≤16^n*P at hp
  change K*offPlaneMass q M≤G*P at ho
  change K*lowerTerms q≤G*P at hl
  change K*((b-a)*G)≤2*(16^n+2*G)*P
  calc
    _≤K*(2*(pairMass M+offPlaneMass q M+lowerTerms q)) := scaled
    _=2*(K*pairMass M+K*offPlaneMass q M+K*lowerTerms q) := by ring
    _≤2*(16^n*P+G*P+G*P) := by omega
    _=_ := by ring

#print axioms other_symmetric_bound
end
end Erdos722.PathTransport
