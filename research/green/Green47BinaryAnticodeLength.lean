import Mathlib

/-! The binary anticode length bound for signs of a family of characters.
Removing a word of maximum weight at most halves the remaining diameter. -/

namespace Green47BinaryAnticodeLength

open Finset

def capacity (w : ℕ) : ℕ :=
  if _h : w=0 then 0 else w+capacity (w/2)
termination_by w
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero _h) (by decide)

theorem capacity_zero : capacity 0=0 := by rw [capacity]; simp

theorem capacity_step {w : ℕ} (hw : 0 < w) : capacity w=w+capacity (w/2) := by
  rw [capacity, dif_neg hw.ne']

theorem binary_formula (w : ℕ) : capacity w+(Nat.digits 2 w).sum=2*w := by
  induction w using Nat.strong_induction_on with
  | h w ih =>
    rcases Nat.eq_zero_or_pos w with rfl|hw
    · simp [capacity_zero]
    · rw [capacity_step hw,Nat.digits_eq_cons_digits_div (by decide) hw.ne',List.sum_cons]
      have v := ih (w/2) (Nat.div_lt_self hw (by decide))
      omega

variable {ι U : Type*}

def weight (D : Finset ι) (χ : ι → U → ℤ) (v : U) : ℕ :=
  ∑ a ∈ D, if χ a v= -1 then 1 else 0

def remain (D : Finset ι) (χ : ι → U → ℤ) (u : U) := D.filter (fun a => χ a u=1)

theorem split (D : Finset ι) (χ : ι → U → ℤ) (u : U)
    (sign : ∀ a∈D, χ a u=1 ∨ χ a u= -1) :
    D.card = weight D χ u+(remain D χ u).card := by
  classical
  have each (a : ι) (ha : a∈D) : (1:ℕ) =
      (if χ a u= -1 then 1 else 0)+(if χ a u=1 then 1 else 0) := by
    rcases sign a ha with h|h <;> simp [h]
  simpa [sum_add_distrib,weight,remain,sum_boole] using
    sum_congr (s₁ := D) rfl each

theorem residual [Mul U] (D : Finset ι) (χ : ι → U → ℤ) (u v : U)
    (sign : ∀ a∈D, ∀ x, χ a x=1 ∨ χ a x= -1)
    (mul : ∀ a∈D, χ a (u*v)=χ a u*χ a v) :
    weight D χ v + weight D χ (u*v) = weight D χ u+2*weight (remain D χ u) χ v := by
  classical
  simp only [weight,remain,sum_filter,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  rw [mul a ha]
  rcases sign a ha u with h|h <;> rcases sign a ha v with j|j <;> simp [h,j]

theorem length [Fintype U] [Nonempty U] [Mul U] (χ : ι → U → ℤ) (w : ℕ) (D : Finset ι)
    (sign : ∀ a∈D, ∀ x, χ a x=1 ∨ χ a x= -1)
    (mul : ∀ a∈D, ∀ u v, χ a (u*v)=χ a u*χ a v)
    (active : ∀ a∈D, ∃ u, χ a u= -1) (bound : ∀ u, weight D χ u ≤ w) :
    D.card ≤ capacity w := by
  classical
  induction w using Nat.strong_induction_on generalizing D with
  | h w ih =>
    rcases Nat.eq_zero_or_pos w with rfl|hw
    · by_cases ne : D.Nonempty
      · obtain ⟨a,ha⟩ := ne
        obtain ⟨v,hv⟩ := active a ha
        have lower := single_le_sum (s := D) (f := fun b => if χ b v= -1 then (1:ℕ) else 0)
          (fun _ _ => Nat.zero_le _) ha
        rw [if_pos hv] at lower
        exact False.elim (by have := bound v; unfold weight at this; omega)
      · rw [not_nonempty_iff_eq_empty.mp ne]; simp
    · obtain ⟨u,_,top⟩ := exists_max_image (univ:Finset U) (weight D χ) univ_nonempty
      have res (v : U) : weight (remain D χ u) χ v ≤ w/2 := by
        have eq := residual D χ u v sign (fun a ha => mul a ha u v)
        have x := top v (mem_univ _)
        have y := top (u*v) (mem_univ _)
        have z := bound u
        omega
      have sub : remain D χ u ⊆ D := filter_subset _ _
      have tail := ih (w/2) (Nat.div_lt_self hw (by decide)) (remain D χ u)
        (fun a ha => sign a (sub ha)) (fun a ha => mul a (sub ha))
        (fun a ha => active a (sub ha)) res
      rw [split D χ u (fun a ha => sign a ha u),capacity_step hw]
      exact Nat.add_le_add (bound u) tail

end Green47BinaryAnticodeLength

#print axioms Green47BinaryAnticodeLength.capacity
#print axioms Green47BinaryAnticodeLength.capacity_zero
#print axioms Green47BinaryAnticodeLength.capacity_step
#print axioms Green47BinaryAnticodeLength.binary_formula
#print axioms Green47BinaryAnticodeLength.weight
#print axioms Green47BinaryAnticodeLength.remain
#print axioms Green47BinaryAnticodeLength.split
#print axioms Green47BinaryAnticodeLength.residual
#print axioms Green47BinaryAnticodeLength.length
