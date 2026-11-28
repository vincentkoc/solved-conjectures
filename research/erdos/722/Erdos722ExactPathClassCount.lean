import Erdos722AffineFlatFixedMass
import Erdos722AffineFlatDimensionSum
import Erdos722ZeroSetBurnside

/-! # Exact count of the unrestricted point-isomorphism classes in the path construction -/
namespace Erdos722.PathTransport
open Finset QuadSwitch FourPoint BinaryFlats
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec

def classNumerator (d : ℕ) :=
  let n := 2^d
  3^n*fixedMass n 0+∑ r∈range (d+1),flatNumber n r*(3^(n-2^r)*fixedMass n (2^r))

theorem exact_class_numerator (d : ℕ) (hd : 3≤d) :
    (fillingClasses d hd).card*4^(2^d)=classNumerator d := by
  let g (m : ℕ) := 3^(2^d-m)*fixedMass (2^d) m
  calc
    _=∑ C : Finset (Cube d), if Closed C then 3^(2^d-C.card)*flatProduct C else 0 :=
      class_count_over_flats d hd
    _=∑ C : Finset (Cube d), if Closed C then g C.card else 0 := by
      apply sum_congr rfl
      intro C _
      by_cases h : Closed C
      · simp only [if_pos h,g,flat_mass h]
      · simp only [if_neg h]
    _=classNumerator d := by simpa only [g,Nat.sub_zero,classNumerator] using sum_by_dimension d g

theorem exact_class_count (d : ℕ) (hd : 3≤d) :
    (fillingClasses d hd).card=classNumerator d/4^(2^d) := by
  rw [←exact_class_numerator d hd,Nat.mul_div_cancel _ (by positivity)]

/-- Counts all unrestricted point-isomorphism classes in the fixed path family on 32 points. -/
theorem thirtytwo_classes :
    (fillingClasses 3 (by decide)).card=38126953072314029194194246359699400579568896314556600658427904 := by
  rw [exact_class_count]
  decide +kernel

#print axioms classNumerator
#print axioms exact_class_numerator
#print axioms exact_class_count
#print axioms thirtytwo_classes
end
end Erdos722.PathTransport
