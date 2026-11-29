import ThetaDiagonalModEight

/-! Carry signs for addition on a cyclic half of a multiplicative orbit. -/
namespace Arxiv.«2501.03234».ThetaHalfOrbitCarry
open Finset
noncomputable section
variable {m : ℕ} [NeZero m]

def carry (i j : ZMod m) : ℤ := if i.val+j.val < m then 1 else -1

def side (i k : ZMod m) : ℤ := if i.val≤k.val then 1 else -1

theorem carry_side (i j : ZMod m) : carry i j=side i (i+j) := by
  unfold carry side
  by_cases h : i.val+j.val < m
  · rw [if_pos h,ZMod.val_add_of_lt h,if_pos (Nat.le_add_right _ _)]
  · rw [if_neg h,ZMod.val_add_of_le (le_of_not_gt h),if_neg]
    have := ZMod.val_lt j
    omega

theorem symmetric_diagonal {α : Type*} [DecidableEq α] (s : Finset α) (f : α → α → ℤ)
    (h : ∀ i j,f i j=f j i) : (∑ i∈s,∑ j∈s,f i j) ≡ ∑ i∈s,f i i [ZMOD 2] := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [sum_insert ha,sum_add_distrib]
    rw [show (∑ i∈s,f i a)=∑ i∈s,f a i from sum_congr rfl (fun i _ => h i a)]
    unfold Int.ModEq at *
    omega

theorem side_quadratic (f : ZMod m → ℤ) :
    (∑ i,∑ k,side i k*f i*f k)=∑ i,(f i)^2 := by
  classical
  let F := fun i k => side i k*f i*f k
  have h (i k : ZMod m) : F i k+F k i=if i=k then 2*(f i)^2 else 0 := by
    by_cases he : i=k
    · subst k;simp [F,side];ring
    · have hne : i.val≠k.val := fun h => he (ZMod.val_injective _ h)
      by_cases hl : i.val < k.val
      · simp [F,side,le_of_lt hl,not_le.mpr hl,he];ring
      · have ht : k.val < i.val := by omega
        simp [F,side,le_of_lt ht,not_le.mpr ht,he];ring
  have H : (∑ i,∑ k,(F i k+F k i))=2*∑ i,(f i)^2 := by simp_rw [h];simp [mul_sum]
  simp_rw [sum_add_distrib] at H
  have rev : (∑ i,∑ k,F k i)=∑ i,∑ k,F i k := sum_comm
  rw [rev] at H
  change (∑ i,∑ k,F i k)=_
  omega

theorem shifted_quadratic (f : ZMod m → ℤ) :
    (∑ i,∑ j,carry i j*f i*f (i+j))=∑ i,(f i)^2 := by
  rw [←side_quadratic f]
  apply sum_congr rfl;intro i _
  simp_rw [carry_side]
  exact Equiv.sum_comp (Equiv.addLeft i) (fun k => side i k*f i*f k)

private theorem below (b : ℕ) (hb : b ≤ m) :
    (∑ k : ZMod m,if k.val < b then (1:ℤ) else 0)=b := by
  have h : (∑ k : ZMod m,if k.val < b then (1:ℤ) else 0)=
      ∑ j∈range m,if j < b then (1:ℤ) else 0 := by
    exact sum_nbij' ZMod.val (fun n : ℕ => (n : ZMod m)) (fun a _ => mem_range.mpr (ZMod.val_lt a))
      (fun _ _ => mem_univ _) (fun a _ => ZMod.natCast_zmod_val a)
      (fun n hn => by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hn)]) (fun _ _ => rfl)
  rw [h,sum_boole]
  have e : (range m).filter (fun j => j < b)=range b := by ext n;simp;omega
  simp [e]

theorem side_row (i : ZMod m) : (∑ k,side i k)=(m:ℤ)-2*i.val := by
  have h (k : ZMod m) : side i k=1-2*(if k.val < i.val then (1:ℤ) else 0) := by
    unfold side
    by_cases e : k.val < i.val
    · simp [e,not_le.mpr e]
    · simp [e,le_of_not_gt e]
  simp_rw [h]
  rw [sum_sub_distrib,←mul_sum,below _ (ZMod.val_lt i).le]
  simp [ZMod.card]

theorem side_col (k : ZMod m) : (∑ i,side i k)=2*((k.val:ℤ)+1)-m := by
  have h (i : ZMod m) : side i k=2*(if i.val < k.val+1 then (1:ℤ) else 0)-1 := by
    unfold side
    by_cases e : i.val≤k.val <;> simp [Nat.lt_succ_iff,e]
  simp_rw [h]
  rw [sum_sub_distrib,←mul_sum,below _ (ZMod.val_lt k)]
  simp [ZMod.card]

theorem carry_row (i : ZMod m) : (∑ j,carry i j)=(m:ℤ)-2*i.val := by
  simp_rw [carry_side]
  rw [show (∑ j,side i (i+j))=∑ k,side i k from Equiv.sum_comp (Equiv.addLeft i) _]
  exact side_row i

#print axioms carry_row
#print axioms side_col
#print axioms symmetric_diagonal
#print axioms shifted_quadratic
end
end Arxiv.«2501.03234».ThetaHalfOrbitCarry
