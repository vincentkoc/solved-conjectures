import Mathlib

/-! Ordinary, alternating and parity-restricted aperiodic correlations. -/

open Finset

namespace Green84SignedLagSections

def lag (s : Finset ℕ) (a b : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ j ∈ s, if j+d∈s then a (j+d)*b j else 0

def twist (a : ℕ → ℝ) (j : ℕ) : ℝ := (-1)^j*a j

def sectionLag (s : Finset ℕ) (a : ℕ → ℝ) (d p : ℕ) : ℝ :=
  ∑ j ∈ s, if j+d∈s ∧ j%2=p then a (j+d)*a j else 0

theorem split (s : Finset ℕ) (a : ℕ → ℝ) (d p : ℕ) (hp : p<2) :
    2*sectionLag s a d p=lag s a a d+(-1)^p*lag s a (twist a) d := by
  unfold sectionLag lag
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  by_cases h : j+d∈s
  · simp only [h,true_and,if_true,twist]
    rcases Nat.mod_two_eq_zero_or_one j with he|ho
    · have v : (-1:ℝ)^j=1 := (Nat.even_iff.mpr he).neg_one_pow
      have H : p=0 ∨ p=1 := by omega
      rcases H with rfl|rfl <;> simp [v,he] <;> ring
    · have v : (-1:ℝ)^j= -1 := (Nat.odd_iff.mpr ho).neg_one_pow
      have H : p=0 ∨ p=1 := by omega
      rcases H with rfl|rfl <;> simp [v,ho] <;> ring
  · simp [h]

theorem swap_twist (s : Finset ℕ) (a : ℕ → ℝ) (d : ℕ) :
    lag s (twist a) a d=(-1)^d*lag s a (twist a) d := by
  unfold lag
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases h : j+d∈s <;> simp [h,twist,pow_add] <;> ring

theorem zero (s : Finset ℕ) (a : ℕ → ℝ) : lag s a a 0=∑ i ∈ s, (a i)^2 := by
  unfold lag
  apply sum_congr rfl
  intro i hi
  simp [hi,sq]

end Green84SignedLagSections
