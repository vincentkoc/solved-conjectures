import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic

/-! Group a finite population by its integral fiber sizes. Positive
power moments annihilate every low-degree weighted histogram test. -/
namespace Erdos478.ProfileRecovery
open Finset Polynomial
open scoped Classical

def frequency {α : Type*} (S : Finset α) (m : α → ℕ) (j : ℕ) := (S.filter (fun x ↦ m x=j)).card

theorem grouped_sum {α : Type*} (S : Finset α) (m : α → ℕ) (D : Finset ℕ)
    (covers : ∀ x∈S,m x∈D) (g : ℕ → ℝ) : ∑ j∈D,(frequency S m j:ℝ)*g j=∑ x∈S,g (m x) := by
  rw [←sum_fiberwise_of_maps_to covers (fun x ↦ g (m x))]
  apply sum_congr rfl
  intro j _
  rw [show (frequency S m j:ℝ)*g j=∑ _x∈S.filter (fun x ↦ m x=j),g j by simp [frequency]]
  exact sum_congr rfl fun x h ↦ congrArg g (mem_filter.mp h).2.symm

def massDifference {α β : Type*} (S : Finset α) (m : α → ℕ) (T : Finset β) (n : β → ℕ) (j : ℕ) : ℤ :=
  (j:ℤ)*((frequency S m j:ℤ)-frequency T n j)

theorem monomial_difference {α β : Type*} (S : Finset α) (m : α → ℕ) (T : Finset β) (n : β → ℕ)
    (D : Finset ℕ) (sc : ∀ x∈S,m x∈D) (tc : ∀ x∈T,n x∈D) (k : ℕ) :
    (∑ j∈D,(massDifference S m T n j:ℝ)*(j:ℝ)^k)=
      (∑ x∈S,(m x:ℝ)^(k+1))-∑ x∈T,(n x:ℝ)^(k+1) := by
  rw [←grouped_sum S m D sc (fun j ↦ (j:ℝ)^(k+1)),←grouped_sum T n D tc (fun j ↦ (j:ℝ)^(k+1)),←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  simp only [massDifference,Int.cast_mul,Int.cast_sub,Int.cast_natCast,pow_succ]
  ring

theorem polynomial_moment_test (D : Finset ℕ) (w : ℕ → ℤ) {r : ℕ}
    (mom : ∀ k,k<r → (∑ j∈D,(w j:ℝ)*(j:ℝ)^k)=0) (P : ℝ[X]) (deg : P.natDegree<r) :
    ∑ j∈D,(w j:ℝ)*P.eval (j:ℝ)=0 := by
  simp only [eval_eq_sum_range,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro k hk
  have h := mom k (by have le := mem_range.mp hk;omega)
  rw [show (∑ j∈D,(w j:ℝ)*(P.coeff k*(j:ℝ)^k))=P.coeff k*∑ j∈D,(w j:ℝ)*(j:ℝ)^k by
    rw [mul_sum];exact sum_congr rfl fun j _ ↦ by ring,h,mul_zero]

theorem variation_bound {α β : Type*} (S : Finset α) (m : α → ℕ) (T : Finset β) (n : β → ℕ)
    (D : Finset ℕ) (sc : ∀ x∈S,m x∈D) (tc : ∀ x∈T,n x∈D) :
    (∑ j∈D,|(massDifference S m T n j:ℝ)|) ≤ (∑ x∈S,(m x:ℝ))+∑ x∈T,(n x:ℝ) := by
  rw [←grouped_sum S m D sc (fun j ↦ (j:ℝ)),←grouped_sum T n D tc (fun j ↦ (j:ℝ)),←sum_add_distrib]
  apply sum_le_sum
  intro j _
  simp only [massDifference,Int.cast_mul,Int.cast_sub,Int.cast_natCast,abs_mul,Nat.abs_cast]
  have bound := abs_sub (frequency S m j:ℝ) (frequency T n j)
  simp only [Nat.abs_cast] at bound
  nlinarith [mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg j : 0≤(j:ℝ))]

end Erdos478.ProfileRecovery

#print axioms Erdos478.ProfileRecovery.frequency
#print axioms Erdos478.ProfileRecovery.grouped_sum
#print axioms Erdos478.ProfileRecovery.massDifference
#print axioms Erdos478.ProfileRecovery.monomial_difference
#print axioms Erdos478.ProfileRecovery.polynomial_moment_test
#print axioms Erdos478.ProfileRecovery.variation_bound
