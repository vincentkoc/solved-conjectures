import Erdos722SmallerFlatGap

/-! # The first correction to the identity term in the exact class count -/
namespace Erdos722.PathTransport
open Finset QuadSwitch FourPoint BinaryFlats
open scoped Classical
noncomputable section

/-- Sum over all translations whose zero set is a hyperplane. -/
def hyperplaneTerm (q : ℕ) := 2*(2^(q+1)-1)*3^(2^q)*planeMass q

/-- Sum over the empty zero set and the nonempty flats below hyperplane size. -/
def lowerTerms (q : ℕ) :=
  let n := 2^(q+1)
  3^n*fixedMass n 0+∑ r∈range q, shiftWeight n r*fixedMass n (2^r)

theorem class_decomposition (q : ℕ) (hq : 2≤q) :
    (fillingClasses (q+1) (by omega)).card*4^(2^(q+1))=
      55296^(blockNumber (2^(q+1)))+hyperplaneTerm q+lowerTerms q := by
  let n := 2^(q+1)
  have h : n-2^q=2^q := by dsimp [n];rw [pow_succ];omega
  have top : shiftWeight n (q+1)=1 := by
    rw [shiftWeight,top_flat_number,Nat.sub_self,pow_zero,mul_one]
  have middle : shiftWeight n q=2*(n-1)*3^(2^q) := by rw [shiftWeight,hyperplane_number,h]
  rw [exact_class_numerator]
  have expand : classNumerator (q+1)=3^n*fixedMass n 0+
      ∑ r∈range ((q+1)+1),shiftWeight n r*fixedMass n (2^r) := by
    simp only [classNumerator,shiftWeight,n,mul_assoc]
  rw [expand,sum_range_succ,sum_range_succ,top,middle,one_mul,identity_mass]
  dsimp only [lowerTerms,hyperplaneTerm,planeMass,n]
  ac_rfl

/-- The entire omitted mass has the exponentially small relative bound obtained
from the per-translation gap and the cardinality of the translation group. -/
theorem lower_terms_bound {q : ℕ} (hq : 2≤q) :
    let n := 2^(q+1)
    2^(blockNumber n/32)*lowerTerms q≤4^n*planeMass q := by
  let n := 2^(q+1)
  let K := 2^(blockNumber n/32)
  have weights : 3^n+(∑ r∈range q,shiftWeight n r)≤4^n := by
    have all := shift_weight_bound (q+1)
    rw [sum_range_succ,sum_range_succ] at all
    change 3^n+((∑ r∈range q,shiftWeight n r)+_+_)≤4^n at all
    omega
  have empty : K*fixedMass n 0≤planeMass q := by
    exact small_mass_gap hq (empty_closed (q+1)) (by simp)
  have sum : (∑ r∈range q,shiftWeight n r*(K*fixedMass n (2^r))) ≤
      ∑ r∈range q,shiftWeight n r*planeMass q := by
    apply sum_le_sum
    intro r hr
    exact Nat.mul_le_mul_left _ (smaller_rank_gap hq (mem_range.mp hr))
  change K*(3^n*fixedMass n 0+∑ r∈range q,shiftWeight n r*fixedMass n (2^r))≤_
  calc
    _=3^n*(K*fixedMass n 0)+∑ r∈range q,shiftWeight n r*(K*fixedMass n (2^r)) := by
      rw [mul_add,mul_sum]
      apply congrArg₂ (·+·)
      · ring
      · apply sum_congr rfl;intro r _;ring
    _≤3^n*planeMass q+∑ r∈range q,shiftWeight n r*planeMass q :=
      Nat.add_le_add (Nat.mul_le_mul_left _ empty) sum
    _≤_ := by rw [←sum_mul,←add_mul];exact Nat.mul_le_mul_right _ weights

#print axioms hyperplaneTerm
#print axioms lowerTerms
#print axioms class_decomposition
#print axioms lower_terms_bound
end
end Erdos722.PathTransport
