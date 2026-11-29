import Green53ShortCapVolumes
import Green53RelativeRelationSieve

/-! # Uniform rank outside a predetermined set of pinned coordinates -/

open scoped Pointwise

open Finset Green53BasisHoles Green53PairedComplements
namespace Green53GrowingBasisCovers
open scoped Classical

theorem fixed_core_rate {K n : ℕ} (C : Finset (Fin K × Fin n)) (t s : ℕ)
    (num : 64≤n) (size : 8*C.card≤n) (few : 16*(K+1)≤2^s) (short : 16*(s*t)≤n) :
    (core_failures C t).card * 2^(n/2) ≤ Fintype.card (Fin K → Frame n) := by
  classical
  have inc : short_supports K n t ⊆ small_subsets (Fin K × Fin n) t :=
    fun T h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.2⟩
  have vol := small_subset_volume (J:=Fin K × Fin n) K n t s (by simp; nlinarith) few short
  let S := (short_supports K n t).card
  have hS : S+1 ≤ 2^(n/4+2) := by
    have h := (card_le_card inc).trans vol
    have pos : 2^1≤(2:ℕ)^(n/4+1) := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp [S]
    rw [show n/4+2=n/4+1+1 by omega,pow_succ]
    omega
  have cost : 2^C.card*(S+1)*2^(n/2) ≤ 2^n-1 := by
    have h := Nat.mul_le_mul_right (2^(n/2)) (Nat.mul_le_mul_left (2^C.card) hS)
    have z : (2:ℕ)^(C.card+(n/4+2)+n/2) < 2^n := Nat.pow_lt_pow_right (by decide) (by omega)
    rw [pow_add,pow_add] at z
    omega
  have a := (core_trial_count C t).trans (Nat.mul_le_mul_right _ (core_support_count C t))
  have p : 0<2^n-1 := by have h : 2^1≤(2:ℕ)^n := Nat.pow_le_pow_right (by decide) (by omega); omega
  apply Nat.le_of_mul_le_mul_left (c:=2^n-1) _ p
  calc
    _ ≤ (2^C.card*(S+1)*2^(n/2))*Fintype.card (Fin K → Frame n) := by
      simpa only [S,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_right (2^(n/2)) a
    _ ≤ _ := by simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
                  Nat.mul_le_mul_right (Fintype.card (Fin K → Frame n)) cost

end Green53GrowingBasisCovers

#print axioms Green53GrowingBasisCovers.fixed_core_rate
