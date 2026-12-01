import Mathlib

open Finset
namespace AgrawalConjecture.HarmonicPeriods

/-- Write a residue column on 1 through kr+t as one progression. -/
theorem column_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M) {r k t j : ℕ}
    (hr : 0 < r) (ht : t < r) (hj : 0 < j) (le : j ≤ r) :
    (∑ i ∈ range (k*r+t), if ((i+1 : ℕ) : ZMod r) = j then f (i+1) else 0) =
      ∑ i ∈ range (if j ≤ t then k+1 else k), f (j+i*r) := by
  classical
  let a := j-1
  have ha : a < r := by dsimp [a]; omega
  have succ : a+1=j := by dsimp [a]; omega
  have char (i : ℕ) : (((i+1 : ℕ) : ZMod r) = j) ↔ i % r = a := by
    rw [← succ,ZMod.natCast_eq_natCast_iff]
    constructor
    · intro hx
      have h := Nat.ModEq.add_right_cancel' 1 hx
      simpa [Nat.ModEq,Nat.mod_eq_of_lt ha] using h
    · intro eq
      exact (show i ≡ a [MOD r] from eq.trans (Nat.mod_eq_of_lt ha).symm).add_right 1
  have cutoff (i : ℕ) : a+i*r < k*r+t ↔ i < (if j ≤ t then k+1 else k) := by
    by_cases c : j ≤ t <;> simp only [c,if_true,if_false]
    · constructor
      · intro lt
        by_contra! reverse
        have h := Nat.mul_le_mul_right r reverse
        rw [Nat.add_mul,one_mul] at h
        omega
      · intro hi
        have := Nat.mul_le_mul_right r (show i ≤ k by omega)
        omega
    · constructor
      · intro lt
        by_contra! reverse
        have := Nat.mul_le_mul_right r reverse
        omega
      · intro hi
        have h := Nat.mul_le_mul_right r (show i+1 ≤ k by omega)
        rw [Nat.add_mul,one_mul] at h
        omega
  simp_rw [char]
  rw [←sum_filter]
  symm
  apply sum_bij (fun i _ => a+i*r)
  · intro i hi
    rw [mem_filter,mem_range,cutoff]
    exact ⟨mem_range.mp hi, by simp [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt ha]⟩
  · intro i _ m _ eq
    exact Nat.eq_of_mul_eq_mul_right hr (Nat.add_left_cancel eq)
  · intro b hb
    obtain ⟨lt,eq⟩ := mem_filter.mp hb
    have id : a+b/r*r=b := by simpa [Nat.mul_comm,eq] using Nat.mod_add_div b r
    exact ⟨b/r,mem_range.mpr ((cutoff _).mp (by rw [id]; exact mem_range.mp lt)),id⟩
  · intro i _
    congr 1
    omega

#print axioms AgrawalConjecture.HarmonicPeriods.column_sum
end AgrawalConjecture.HarmonicPeriods
