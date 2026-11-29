import Mathlib

/-! Signed pair-sum tests and their products in a positional digit system. -/
namespace Green35SidonSignedDigits
open Finset

/-- Test the signed pair sums against an arbitrary bounded function on the sum.
This allows equal integer sums from different digit carries. -/
def TestBound {k : ℕ} (e : Fin k→ℤ) (C : ℤ) : Prop :=
  ∀ f : ℕ→ℤ, ∀ b : ℤ, (∀ z, |f z|≤b) →
    |∑ i : Fin k, ∑ j : Fin k,e i*e j*f (i.val+j.val)| ≤ C*b

def seed (i : Fin 16) : ℤ := if i∈({2,4,5,7,11,15} : Finset (Fin 16)) then -1 else 1

private def digitSum (i j : Fin 16) : Fin 31 := ⟨i.val+j.val,by omega⟩

private def coefficient (z : Fin 31) : ℤ :=
  ∑ i : Fin 16,∑ j : Fin 16,if z=digitSum i j then seed i*seed j else 0

/-- The coefficient norm is 62, strictly below 16 to the power 3/2. -/
theorem seed_mass : ∑ z : Fin 31,|coefficient z|=62 := by decide

theorem seed_bound : TestBound seed 62 := by
  intro f b bounded
  have group : (∑ z : Fin 31,coefficient z*f z)=
      ∑ i : Fin 16,∑ j : Fin 16,seed i*seed j*f (i.val+j.val) := by
    simp only [coefficient,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    apply sum_congr rfl; intro i _
    rw [sum_comm]
    apply sum_congr rfl; intro j _
    exact Fintype.sum_ite_eq' (digitSum i j) (fun x => seed i*seed j*f x.val)
  rw [←group]
  calc |∑ z : Fin 31,coefficient z*f z| ≤ ∑ z : Fin 31,|coefficient z*f z| :=
          abs_sum_le_sum_abs _ _
       _ ≤ ∑ z : Fin 31,|coefficient z| * b := sum_le_sum fun z _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (bounded z) (abs_nonneg _)
       _ = 62*b := by rw [←sum_mul,seed_mass]

/-- Positional product signs multiply the bounds on signed pair sums. -/
def tensor {k l : ℕ} (e : Fin k→ℤ) (d : Fin l→ℤ) (i : Fin (k*l)) : ℤ :=
  e (finProdFinEquiv.symm i).1*d (finProdFinEquiv.symm i).2

theorem tensor_bound {k l : ℕ} {e : Fin k→ℤ} {d : Fin l→ℤ} {C D : ℤ}
    (he : TestBound e C) (hd : TestBound d D) : TestBound (tensor e d) (C*D) := by
  intro f b bounded
  let h (t : ℕ) := ∑ r : Fin l,∑ s : Fin l,d r*d s*f (l*t+(r.val+s.val))
  have small (t) : |h t|≤D*b := hd (fun n => f (l*t+n)) b (fun n => bounded _)
  have high := he h (D*b) small
  have segment (g : Fin (k*l)→ℤ) : (∑ x,g x)=∑ i : Fin k,∑ r : Fin l,g (finProdFinEquiv (i,r)) := by
    simpa only [Fintype.sum_prod_type] using (finProdFinEquiv.sum_comp g).symm
  have expanded : (∑ x : Fin (k*l),∑ y : Fin (k*l),tensor e d x*tensor e d y*f (x.val+y.val))=
      ∑ i : Fin k,∑ j : Fin k,e i*e j*h (i.val+j.val) := by
    rw [segment]
    apply sum_congr rfl; intro i _
    simp_rw [segment fun y : Fin (k*l) => _]
    rw [sum_comm]
    apply sum_congr rfl; intro j _
    simp only [tensor,Equiv.symm_apply_apply,h,mul_sum]
    apply sum_congr rfl;intro r _
    apply sum_congr rfl;intro s _
    change e i*d r*(e j*d s)*f (_+_)=e i*e j*(d r*d s*f _)
    have same : (finProdFinEquiv (i,r)).val+(finProdFinEquiv (j,s)).val=
        l*(i.val+j.val)+(r.val+s.val) := by change _+l*_+(_+l*_)=_;ring
    rw [same];ring
  rw [expanded,mul_assoc]
  exact high

/-- A family of sign sequences with pair-sum error at most `62^d` at length `16^d`. -/
theorem digit_signs (d : ℕ) : ∃ e : Fin (16^d)→ℤ,
    (∀ i,e i=1 ∨ e i= -1) ∧ TestBound e ((62:ℤ)^d) := by
  induction d with
  | zero =>
    refine ⟨fun _ => 1,fun _ => Or.inl rfl,?_⟩
    intro f b bounded
    simpa using bounded 0
  | succ d ih =>
    obtain ⟨e,sgn,bound⟩ := ih
    rw [pow_succ,pow_succ]
    refine ⟨tensor e seed,?_,tensor_bound bound seed_bound⟩
    intro i
    unfold tensor
    rcases sgn (finProdFinEquiv.symm i).1 with a|a <;> rw [a] <;> unfold seed <;> split <;> norm_num

#print axioms digit_signs
#print axioms seed_mass
#print axioms seed_bound
#print axioms tensor_bound
end Green35SidonSignedDigits
