import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-! # An exact lower bound on conditioning at the integral mean -/

open scoped Pointwise

open Finset
namespace Green51UniformSliceFlatLaw
open scoped Classical

def layer_weight (N R j : ℕ) : ℕ := N.choose j*R^(N-j)

theorem weight_step {N R j : ℕ} (small : j<N) :
    layer_weight N R (j+1)*((j+1)*R)=layer_weight N R j*(N-j) := by
  have e : N-j=N-(j+1)+1 := by omega
  calc _ = (N.choose (j+1)*(j+1))*(R^(N-(j+1))*R) := by unfold layer_weight;ring
       _ = _ := by rw [Nat.choose_succ_right_eq,←pow_succ,←e];unfold layer_weight;ring

theorem at_mean {N R s : ℕ} (size : N=(R+1)*s) (rp : 0<R) (j : ℕ) (hj : j ≤ N) :
    layer_weight N R j ≤ layer_weight N R s := by
  have rs : s ≤ N := by rw [size];nlinarith
  have up (i : ℕ) (lt : i< s) : layer_weight N R i ≤ layer_weight N R (i+1) := by
    have coef : (i+1)*R ≤ N-i := by
      have h := Nat.mul_le_mul_left (R+1) (by omega : i+1 ≤ s)
      have h' : (i+1)*R+(i+1) ≤ N := by rw [size];nlinarith only [h]
      omega
    apply Nat.le_of_mul_le_mul_right (c:=(i+1)*R) _ (by positivity)
    rw [weight_step (lt_of_lt_of_le lt rs)]
    exact Nat.mul_le_mul_left _ coef
  have down (i : ℕ) (base : s ≤ i) (lt : i<N) : layer_weight N R (i+1) ≤ layer_weight N R i := by
    have coef : N-i ≤ (i+1)*R := by
      have h := Nat.mul_le_mul_left (R+1) base
      rw [size] at lt ⊢
      have h' : (R+1)*s ≤ i*R+i := by nlinarith only [h]
      have he : (i+1)*R=i*R+R := by ring
      omega
    apply Nat.le_of_mul_le_mul_right (c:=(i+1)*R) _ (by positivity)
    rw [weight_step lt]
    exact Nat.mul_le_mul_left _ coef
  rcases le_total j s with h|h
  · have go (l : ℕ) (start : j ≤ l) (stop : l ≤ s) : layer_weight N R j ≤ layer_weight N R l := by
      induction l,start using Nat.le_induction with
      | base => rfl
      | succ l _ ih => exact (ih (by omega)).trans (up l (by omega))
    exact go s h le_rfl
  · induction j,h using Nat.le_induction with
    | base => rfl
    | succ j h ih => exact (down j h (by omega)).trans (ih (by omega))

theorem modal_budget {N R s : ℕ} (size : N=(R+1)*s) (rp : 0<R) :
    (R+1)^N ≤ (N+1)*layer_weight N R s := by
  calc (R+1)^N=(1+R)^N := by rw [Nat.add_comm 1 R]
       _ = ∑ i∈range (N+1),layer_weight N R i := by rw [add_pow];simp [layer_weight,mul_comm]
       _ ≤ ∑ _i∈range (N+1),layer_weight N R s := sum_le_sum fun i hi => at_mean size rp i (by simpa using mem_range.mp hi)
       _ = _ := by simp

end Green51UniformSliceFlatLaw

#print axioms Green51UniformSliceFlatLaw.layer_weight
#print axioms Green51UniformSliceFlatLaw.weight_step
#print axioms Green51UniformSliceFlatLaw.at_mean
#print axioms Green51UniformSliceFlatLaw.modal_budget
