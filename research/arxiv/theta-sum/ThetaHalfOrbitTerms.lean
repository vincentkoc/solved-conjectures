import ThetaHalfOrbitCarry

/-! Linear, quadratic and diagonal terms of a signed binary matrix on a cyclic orbit. -/
namespace Arxiv.«2501.03234».ThetaHalfOrbitTerms
open Finset ThetaHalfOrbitCarry
noncomputable section
variable {m : ℕ} [NeZero m]
abbrev cellSum (F : ZMod m → ZMod m → ℤ) := ∑ i,∑ j,F i j

def count (f : ZMod m → ℤ) := ∑ i,f i
def moment (f : ZMod m → ℤ) := ∑ i,(i.val:ℤ)*f i
def wrap (i j : ZMod m) : ℤ := if m ≤ i.val+j.val then 1 else 0

theorem carry_comm (i j : ZMod m) : carry i j=carry j i := by simp [carry,add_comm]
theorem carry_wrap (i j : ZMod m) : carry i j=1-2*wrap i j := by
  unfold carry wrap
  by_cases h : i.val+j.val < m
  · simp [h,not_le.mpr h]
  · simp [h,le_of_not_gt h]

theorem right_term (f : ZMod m → ℤ) : cellSum (fun i j => carry i j*f i)=(m:ℤ)*count f-2*moment f := by
  unfold cellSum count moment
  simp_rw [←sum_mul,carry_row,sub_mul,mul_assoc]
  rw [sum_sub_distrib,←mul_sum,←mul_sum]

theorem target_term (f : ZMod m → ℤ) :
    cellSum (fun i j => carry i j*f (i+j))=(2-(m:ℤ))*count f+2*moment f := by
  unfold cellSum
  have rot (i : ZMod m) : (∑ j,carry i j*f (i+j))=∑ k,side i k*f k := by
    simp_rw [carry_side]
    exact Equiv.sum_comp (Equiv.addLeft i) (fun k => side i k*f k)
  simp_rw [rot]
  rw [sum_comm]
  simp_rw [←sum_mul,side_col]
  have eqn (k : ZMod m) : (2*((k.val:ℤ)+1)-m)*f k=(2-m)*f k+2*(k.val*f k) := by ring
  simp_rw [eqn]
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  rfl

theorem total_carry : cellSum (fun i j : ZMod m => carry i j)=(m:ℤ) := by
  have L := right_term (m:=m) (fun _ => 1)
  have R := target_term (m:=m) (fun _ => 1)
  simp only [mul_one,count,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at L R
  linarith only [L,R]

theorem source_pair (f : ZMod m → ℤ) :
    cellSum (fun i j => carry i j*f i*f j)=
    (count f)^2-2*cellSum (fun i j => wrap i j*f i*f j) := by
  have pt (i j : ZMod m) : carry i j*f i*f j=f i*f j-2*(wrap i j*f i*f j) := by
    rw [carry_wrap];ring
  unfold cellSum count
  simp_rw [pt,sum_sub_distrib,←mul_sum]
  rw [←sum_mul,pow_two]

theorem wrap_diagonal (f : ZMod m → ℤ) (hf : ∀ i,(f i)^2=f i) :
    cellSum (fun i j => wrap i j*f i*f j) ≡ ∑ i,wrap i i*f i [ZMOD 2] := by
  have H := symmetric_diagonal univ (fun i j => wrap i j*f i*f j)
    (fun i j => by unfold wrap;rw [add_comm i.val j.val];ring)
  simpa only [←mul_assoc,show ∀ i : ZMod m,wrap i i*f i*f i=wrap i i*f i from
    fun i => by rw [mul_assoc,←sq,hf]] using H

theorem cubic_diagonal (f : ZMod m → ℤ) (hf : ∀ i,(f i)^2=f i) :
    cellSum (fun i j => carry i j*f i*f j*f (i+j)) ≡ ∑ i,f i*f (i+i) [ZMOD 2] := by
  have H := symmetric_diagonal univ (fun i j => carry i j*f i*f j*f (i+j))
    (fun i j => by rw [carry_comm i j,add_comm i j];ring)
  apply H.trans
  apply Int.ModEq.sum
  intro i _
  rw [show carry i i*f i*f i=carry i i*f i by rw [mul_assoc,←sq,hf]]
  have h : carry i i ≡ 1 [ZMOD 2] := by unfold carry;split <;> decide
  simpa using (h.mul_right (f i)).mul_right (f (i+i))

#print axioms total_carry
#print axioms wrap_diagonal
#print axioms cubic_diagonal
end
end Arxiv.«2501.03234».ThetaHalfOrbitTerms
