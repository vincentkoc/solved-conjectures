import Erdos722SelectedClassMass
import Erdos722PathMotionMoments

/-! # From translation incidences to symmetric Steiner isomorphism classes -/
namespace Erdos722.PathTransport
open Finset QuadCompletion QuadSwitch FourPoint
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec

def SinglePlane (q : ℕ) (S : Finset (Cube (q+1) → Fibre)) := S.card=1 ∧ offDegree q S=0

def involutionClasses (q : ℕ) (hq : 2≤q) := selectedClasses (q+1) (by omega) (SinglePlane q)

def HasMotion {d : ℕ} (S : Finset (Cube d → Fibre)) := 0<S.card

def symmetricClasses (q : ℕ) (hq : 2≤q) :=
  selectedClasses (q+1) (by omega) HasMotion

theorem involution_subset (q : ℕ) (hq : 2≤q) : involutionClasses q hq⊆symmetricClasses q hq := by
  rintro c hc
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hc
  have good : SinglePlane q _ := (mem_filter.mp ha).2
  apply mem_image_of_mem
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  change 0<(motions _ a).card
  rw [good.1];decide

private theorem charge (q : ℕ) (S : Finset (Cube (q+1) → Fibre)) :
    2*S.card≤(if SinglePlane q S then S.card+1 else 0)+2*(S.card*(S.card-1)+offDegree q S) := by
  split
  · rename_i h;rw [h.1];omega
  · rename_i h
    by_cases many : 2≤S.card
    · have le : S.card≤S.card*(S.card-1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    · have : S.card≠1 ∨ offDegree q S≠0 := not_and_or.mp h
      omega

theorem class_sandwich {q : ℕ} (hq : 2≤q) :
    let G := 4^(2^(q+1))
    let M := pathArray (q+1) (by omega)
    2*hyperplaneTerm q≤(involutionClasses q hq).card*G+2*(pairMass M+offPlaneMass q M) ∧
      (symmetricClasses q hq).card*G≤2*(hyperplaneTerm q+lowerTerms q) := by
  let M := pathArray (q+1) (by omega : 3≤q+1)
  let m := motions M
  have first := first_motion_sum hq
  have second := second_motion_sum M
  have off := off_motion_sum q M
  have lower := selected_class_mass (q+1) (by omega) (SinglePlane q)
  have upper := selected_class_mass (q+1) (by omega) HasMotion
  change (∑ a, (m a).card)=hyperplaneTerm q+lowerTerms q at first
  change (∑ a, (m a).card*((m a).card-1))=pairMass M at second
  change (∑ a, offDegree q (m a))=offPlaneMass q M at off
  change (involutionClasses q hq).card*_=∑ a, if SinglePlane q (m a) then (m a).card+1 else 0 at lower
  change (symmetricClasses q hq).card*_=∑ a, if HasMotion (m a) then (m a).card+1 else 0 at upper
  refine ⟨?_,?_⟩
  · have h := sum_le_sum (s:=univ) (fun (a : AllFillings (q+1)) _ => charge q (m a))
    rw [←mul_sum,sum_add_distrib,←mul_sum,sum_add_distrib,first,second,off,←lower] at h
    change 2*hyperplaneTerm q≤_+2*(pairMass M+offPlaneMass q M)
    omega
  · rw [upper,←first,mul_sum]
    apply sum_le_sum
    intro a _
    unfold HasMotion
    split <;> omega

#print axioms SinglePlane
#print axioms involutionClasses
#print axioms HasMotion
#print axioms symmetricClasses
#print axioms involution_subset
#print axioms class_sandwich
end
end Erdos722.PathTransport
