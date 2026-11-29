import Green33FiveClassKernelBudget
import Green33BasisComplementSurplus

/-! Integral kernel sizes remove the additive correction from the real
benchmark. At twice-square kernel orders, equality would force a tiling. -/
namespace Green33MixedKernel
open Finset Green33ReflectionRigidity
open scoped Classical Pointwise

theorem five_integer_floor (b c k n : ℕ) (four : 4 ≤ n) (order : 2*n ≤ b^2+2)
    (mixed : n ≤ b*c) (budget : 2*b+c ≤ k) : 25*n ≤ 2*k^2 := by
  by_cases small : 2*c ≤ b
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le small
    have square := Nat.pow_le_pow_left budget 2
    rw [hd] at mixed square
    nlinarith only [mixed,square,Nat.zero_le (d*c),Nat.zero_le (d^2)]
  · have lin : 5*b+1 ≤ 2*k := by omega
    have square := Nat.pow_le_pow_left lin 2
    by_cases big : 5 ≤ b
    · nlinarith only [order,square,big]
    · have possibilities : b=3 ∨ b=4 := by
        by_contra! no
        have h : b ≤ 2 := by omega
        have hh := Nat.pow_le_pow_left h 2
        nlinarith only [hh,order,four]
      rcases possibilities with rfl|rfl
      · have upper : n ≤ 5 := by omega
        nlinarith only [upper,square]
      · have upper : n ≤ 9 := by omega
        have low : 11 ≤ k := by omega
        have pow := Nat.pow_le_pow_left low 2
        nlinarith only [upper,pow]

theorem twice_square_sizes (b c t : ℕ) (positive : 1 ≤ t) (order : 4*t^2 ≤ b^2+2)
    (mixed : 2*t^2 ≤ b*c) (budget : 2*b+c ≤ 5*t) : b=2*t ∧ c=t := by
  have lb : 2*t ≤ b := by
    by_contra! h
    have small : b+1 ≤ 2*t := by omega
    have square := Nat.pow_le_pow_left small 2
    have bt : 1 ≤ b := by by_contra! zero; simp [show b=0 by omega] at mixed; nlinarith
    nlinarith only [order,square,bt]
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le lb
  rw [hd] at budget mixed
  have squeeze : c+2*d ≤ t := by omega
  have product := Nat.mul_le_mul_left (2*t+d) squeeze
  have dt : d ≤ d*t := Nat.le_mul_of_pos_right d positive
  have dz : d=0 := by nlinarith only [mixed,product,dt,Nat.zero_le (d^2)]
  subst d
  simp only [add_zero] at hd budget mixed squeeze
  refine ⟨hd,le_antisymm squeeze ?_⟩
  by_contra! strictly
  have upper := Nat.mul_le_mul_left (2*t) (show c+1 ≤ t by omega)
  nlinarith only [upper,mixed,positive]

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem finite_five_floor (π : G →+ ZMod 5) (onto : Function.Surjective π)
    (A : Finset G) (full : A+A=univ) (support : ∀ a∈A,π a∈fiveLabels)
    (four : 4 ≤ Fintype.card π.ker) : 25*Fintype.card π.ker ≤ 2*A.card^2 := by
  classical
  obtain ⟨B,C,BB,BC,cap⟩ := (five_kernel_budget π onto A.card).mp ⟨A,full,support,le_rfl⟩
  have mixed : Fintype.card π.ker ≤ B.card*C.card := by simpa only [BC,card_univ] using
    (card_add_le : (B+C).card ≤ B.card*C.card)
  exact five_integer_floor _ _ _ _ four (order_bound B BB) mixed cap

theorem twice_square_strict (π : G →+ ZMod 5) (onto : Function.Surjective π)
    (A : Finset G) (full : A+A=univ) (support : ∀ a∈A,π a∈fiveLabels)
    (t : ℕ) (three : 3 ≤ t) (size : Fintype.card π.ker=2*t^2) : 5*t < A.card := by
  classical
  by_contra! cap
  obtain ⟨B,C,BB,BC,budget⟩ := (five_kernel_budget π onto (5*t)).mp ⟨A,full,support,cap⟩
  have order := order_bound B BB
  rw [size] at order
  have mixed := card_add_le (s:=B) (t:=C)
  rw [BC,card_univ,size] at mixed
  obtain ⟨b,c⟩ := twice_square_sizes _ _ t (by omega) (by nlinarith only [order]) mixed budget
  have joint := joint_surplus B C BB BC
  rw [b,c,size] at joint
  have sq : (2*t)^2=2*(2*t^2) := by ring
  have prod : 2*t*t=2*t^2 := by ring
  rw [sq,prod,Nat.sub_self,Nat.sub_self] at joint
  omega

#print axioms five_integer_floor
#print axioms twice_square_sizes
#print axioms finite_five_floor
#print axioms twice_square_strict
end Green33MixedKernel
