import Erdos478LocalCollisionResultant
import Mathlib.Algebra.BigOperators.Intervals

/-! Cancellation of the factors common to two factorial intervals. -/
namespace Erdos478.EndpointSpacing
open Finset Polynomial
noncomputable section

private theorem cancel_products {R ι : Type*} [CommRing R] [DecidableEq ι]
    (A B : Finset ι) (f : ι → R) (ha : ∏ i∈A, f i = 1) :
    ((∏ i∈B, f i)-1)*(∏ i∈A\B, f i) = (∏ i∈B\A, f i)-(∏ i∈A\B, f i) := by
  have a := prod_inter_mul_prod_sdiff A B f
  have b := prod_inter_mul_prod_sdiff B A f
  rw [inter_comm B A] at b
  rw [← b, sub_mul, one_mul, mul_right_comm, a, ha, one_mul]

/-- Products giving a factorial quotient on the half-open integer interval. -/
def segment (t k : ℕ) : Finset ℕ := Ico (t+1) (t+k+1)

theorem segment_eval (t k : ℕ) (z : ℂ) :
    (LocalSpacing.translatedGap ℂ (t+k) k).eval z =
      (∏ i∈segment t k, (z+i))-1 := by
  simp only [LocalSpacing.translatedGap,taylor_eval,eval_sub,eval_one,
    descPochhammer_eval_eq_prod_range,Nat.cast_add,segment,prod_Ico_eq_prod_range]
  rw [show t+k+1-(t+1)=k by omega]
  congr 1
  rw [←prod_range_reflect (fun j : ℕ => z+((t:ℂ)+(1:ℕ)+(j:ℂ))) k]
  apply prod_congr rfl
  intro j hj
  have le : j≤k-1 := by have := mem_range.mp hj;omega
  have pos : 1≤k := by have := mem_range.mp hj;omega
  push_cast [Nat.cast_sub le,Nat.cast_sub pos]
  ring

theorem cancel_at_root (k l t : ℕ) {z : ℂ}
    (hz : (LocalSpacing.translatedGap ℂ k k).IsRoot z) :
    (LocalSpacing.translatedGap ℂ (t+l) l).eval z *
        (∏ j∈segment 0 k \ segment t l,(z+j)) =
      (∏ j∈segment t l \ segment 0 k,(z+j)) -
        ∏ j∈segment 0 k \ segment t l,(z+j) := by
  rw [segment_eval]
  apply cancel_products
  have h := segment_eval 0 k z
  rw [Nat.zero_add] at h
  exact sub_eq_zero.mp (h.symm.trans hz)

#print axioms segment_eval
#print axioms cancel_at_root
end
end Erdos478.EndpointSpacing
