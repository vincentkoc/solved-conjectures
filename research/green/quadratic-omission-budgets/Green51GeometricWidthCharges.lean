import Green51BinaryHalfScaleBudgets

/-! # The total cost of the common widths over successive omission bins -/

open scoped Pointwise

open Finset
open scoped Classical BigOperators

namespace Green51SharedLines

theorem width_sum (a e : ℕ) (le : e ≤ a) :
    (∑ i ∈ range (e+1),2^(a-i))+2^(a-e)=2*2^a := by
  induction e with
  | zero => simp [two_mul]
  | succ e ih =>
    have old := ih (by omega)
    have step : 2^(a-e)=2^(a-(e+1))*2 := by
      rw [←pow_succ];congr 1;omega
    rw [sum_range_succ]
    rw [step] at old
    omega

def charge (m b i d R n : ℕ) :=
  n*(2^(m-(b+i+6)) + (if i=0 then d*R^2*2^(b+6) else 256*d))

def totalCharge (m b L d R n : ℕ) :=
  n*(2*2^(m-(b+6)) + d*R^2*2^(b+6) + (L+1)*(256*d))

theorem charge_sum {m b L : ℕ} (le : b+L+6 ≤ m) (d R n : ℕ) :
    ∑ i ∈ range (L+1),charge m b i d R n ≤ totalCharge m b L d R n := by
  let a := m-(b+6)
  have geom : ∑ i ∈ range (L+1),2^(m-(b+i+6)) ≤ 2*2^a := by
    have eq (i : ℕ) : m-(b+i+6)=a-i := by dsimp [a];omega
    simp only [eq]
    have old := width_sum a L (by dsimp [a];omega)
    exact (Nat.le_add_right _ _).trans old.le
  let light := d*R^2*2^(b+6)
  have rest : ∑ i ∈ range (L+1),(if i=0 then light else 256*d) ≤ light+(L+1)*(256*d) := by
    calc _ ≤ ∑ i ∈ range (L+1),((if i=0 then light else 0)+256*d) := by
              apply sum_le_sum
              intro i _;by_cases zero : i=0 <;> simp [zero]
         _ = _ := by simp [sum_add_distrib]
  simp only [charge,←mul_sum,sum_add_distrib]
  exact Nat.mul_le_mul_left _ ((Nat.add_le_add geom rest).trans_eq (by dsimp [light,totalCharge];ring))

end Green51SharedLines

#print axioms Green51SharedLines.width_sum
#print axioms Green51SharedLines.charge_sum
