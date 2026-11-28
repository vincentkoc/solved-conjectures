import Erdos722FullPointMotionCount
import Erdos722FillingIncidenceMoments
import Erdos722SymmetryErrorBudget

/-! # Incidence moments for the full point groups of the path family -/
namespace Erdos722.PathTransport
open Finset QuadCompletion QuadSwitch FourPoint FillingIncidences
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec

/-- Number of nonidentity symmetries with a zero set of size different from a hyperplane. -/
def offDegree (q : ℕ) (S : Finset (Cube (q+1) → Fibre)) :=
  (S.filter fun t => (zeroSites t).card≠2^q).card

private theorem first_nonzero {d : ℕ} (M : Matching (Cube d)) :
    (∑ a, (motions M a).card)=∑ t∈(univ : Finset (Cube d → Fibre)).erase 0, fixedCount M t := by
  classical
  refine (sum_congr rfl ?_).trans ((first_incidence (fun t => t≠0) (fun t a => Preserves M t a)).trans ?_)
  · intro a _
    apply congrArg card
    ext t
    simp [motions]
  · have eq : (univ : Finset (Cube d → Fibre)).erase 0=univ.filter (fun t => t≠0) := by ext t;simp
    rw [eq,sum_filter]
    apply sum_congr rfl
    intro t _
    split <;> rfl

theorem first_motion_sum {q : ℕ} (hq : 2≤q) :
    (∑ a, (motions (pathArray (q+1) (by omega)) a).card)=hyperplaneTerm q+lowerTerms q := by
  let d := q+1
  let hd : 3≤d := by dsimp [d];omega
  let M := pathArray d hd
  let G := Cube d → Fibre
  let T := 55296^(blockNumber (2^d))
  let F := fixedCount M
  have zero : F 0=T := by
    have h (a : AllFillings d) : Preserves M 0 a := (preserves_iff_translate ..).mpr (translate_zero hd a)
    change Nat.card {a : AllFillings d // Preserves M 0 a}=_
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv h),full_card]
  have full := filling_burnside d hd
  have decomp := class_decomposition q hq
  change (fillingClasses d hd).card*4^(2^d)=T+hyperplaneTerm q+lowerTerms q at decomp
  have split := sum_erase_add (univ : Finset G) F (mem_univ (0:G))
  change _+F 0=∑ t : G,F t at split
  rw [zero] at split
  have mass := first_nonzero M
  change (∑ a,(motions M a).card)=∑ t∈univ.erase (0:G),F t at mass
  change (fillingClasses d hd).card*4^(2^d)=∑ t : G,F t at full
  change (∑ a,(motions M a).card)=_
  omega

theorem second_motion_sum {d : ℕ} (M : Matching (Cube d)) :
    (∑ a, let n := (motions M a).card; n*(n-1))=pairMass M := by
  classical
  refine (sum_congr rfl ?_).trans ((second_incidence (fun t => t≠0) (fun t a => Preserves M t a)).trans ?_)
  · intro a _
    apply congrArg (fun n : ℕ => n*(n-1))
    apply congrArg card
    ext t
    simp [motions]
  · apply sum_congr rfl
    intro t _
    apply sum_congr rfl
    intro u _
    split <;> rfl

theorem off_motion_sum (q : ℕ) (M : Matching (Cube (q+1))) :
    (∑ a, offDegree q (motions M a))=offPlaneMass q M := by
  refine (sum_congr rfl ?_).trans ((first_incidence
    (fun t => t≠0 ∧ (zeroSites t).card≠2^q) (fun t a => Preserves M t a)).trans ?_)
  · intro a _
    apply congrArg card
    ext t
    simp only [motions,mem_filter,mem_univ,true_and]
    tauto
  · apply sum_congr rfl
    intro t _
    split <;> rfl

#print axioms offDegree
#print axioms first_motion_sum
#print axioms second_motion_sum
#print axioms off_motion_sum
end
end Erdos722.PathTransport
