import Green51TwoCoefficientThreshold
import Green51CubicCriticalMatrixProfile

/-! # uniform tails for the first successful cubic graph prefix -/

open scoped Pointwise

open Finset Module Green51FibreBalance Green51EvenRelationCovers Green51PowerOrbitOptima
open scoped Classical

namespace Green51CubicStoppingTimes

variable {I K : Type*} [Fintype I] [Field K] [CharP K 2] [Algebra F K] [Fintype K]

theorem window_size {m : ℕ} (hm : 2 ≤ m) (card : Fintype.card K=2^m) (e : ℕ)
    (full : ∀ s : K,s≠0 ↔ s∈orbit K (2^(e+m)-3)) :
    let M := (orbit K (2^(e+m)-3)).card*Fintype.card K
    2^(2*m-1) ≤ M ∧ M ≤ 2^(2*m) := by
  have orb : orbit K (2^(e+m)-3)=univ.erase 0 := by
    ext s
    simpa using (full s).symm
  simp only [orb,card_erase_of_mem (mem_univ (0:K)),card_univ,card]
  have hs : m-1+1=m := by omega
  have lower : 2^(m-1) ≤ 2^m-1 := by
    have p := Nat.one_le_two_pow (n := m-1)
    have h := pow_succ (2:ℕ) (m-1)
    rw [hs] at h
    omega
  constructor
  · rw [show 2*m-1=m-1+m by omega,pow_add]
    exact Nat.mul_le_mul_right _ lower
  · rw [two_mul,pow_add]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

theorem physical_tails {m : ℕ} (hm : 2 ≤ m) (dim : finrank F K=m) (z : I → K) (e t : ℕ)
    (full : ∀ s : K,s≠0 ↔ s∈orbit K (2^(e+m)-3)) :
    (Fintype.card I+t+1 ≤ 2*m → coverProbability z e ≤ (1/2:ℝ)^t) ∧
    (2*m+t ≤ Fintype.card I → 1-coverProbability z e ≤ (1/2:ℝ)^t) := by
  have card : Fintype.card K=2^m := by rw [Module.card_eq_pow_finrank (K := F),ZMod.card,dim]
  have size := window_size hm card e full
  have h := Green51RandomCubicWindow.dyadic hm card z e t
  have convert_bound (x : ℚ) (hx : x*(2:ℚ)^t ≤ 1) : (x:ℝ) ≤ (1/2:ℝ)^t := by
    have r := (Rat.cast_le (K := ℝ)).mpr hx
    push_cast at r
    rw [one_div_pow,le_div_iff₀ (by positivity)]
    exact r
  constructor
  · intro small
    have powers : 2^(Fintype.card I+t) ≤ 2^(2*m-1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have r := convert_bound _ (h.1 (powers.trans size.1))
    push_cast at r
    exact r
  · intro big
    have powers := Nat.mul_le_mul_right (2^t) size.2
    rw [←pow_add] at powers
    have r := convert_bound _ (h.2 (powers.trans (Nat.pow_le_pow_right (by decide) big)))
    push_cast at r
    exact r

end Green51CubicStoppingTimes

#print axioms Green51CubicStoppingTimes.window_size
#print axioms Green51CubicStoppingTimes.physical_tails
