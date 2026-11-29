import HosoyaIndependentShiftSupport

/-! Independent shifts give primality obstructions on the original affine progression. -/
namespace Arxiv.«2211.10788».SignedPrimeGcd
open Finset SignedPrimeTails CunninghamChain.PrimeSeedSieve
open scoped Classical
noncomputable section

def affineTests (b d : ℕ) (C : Finset ℤ) : Finset Test := C.image fun c => ⟨c,b,d,1⟩

theorem affine_good (b : ℕ) {d : ℕ} (dp : 0<d) (C : Finset ℤ) : good (affineTests b d C) := by
  intro t ht
  obtain ⟨c,_,rfl⟩ := mem_image.mp ht
  exact ⟨dp,Nat.zero_lt_one⟩

private theorem linear_lower (n : ℕ) : 2*n<lucasFibonacciSum n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h₀ h₁ =>
    rcases n with _|n
    · decide
    · rw [lucas_fibonacci_sum_recurrence]
      omega

theorem prime_hits_affine {b d p : ℕ} (C : Finset ℤ) (dp : 0<d) (large : C.sup Int.natAbs<p)
    (term : (lucasFibonacciSum (b+d*p)).Prime) : hit (affineTests b d C) p := by
  intro t ht
  obtain ⟨c,hc,rfl⟩ := mem_image.mp ht
  have off := (le_sup (f:=Int.natAbs) hc).trans_lt large
  have grow := linear_lower (b+d*p)
  have le := Nat.mul_le_mul_right p dp
  have pos : 0<((p:ℤ)+c).natAbs := by omega
  have small : ((p:ℤ)+c).natAbs < lucasFibonacciSum (b+d*p) := by omega
  exact (term.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt pos small)).symm

theorem affine_obstruction {b d A : ℕ} (C : Finset ℤ) (dp : 0<d) (ap : 0<A) (ret : A∣Nat.fib A)
    (none : ¬(localUnits (affineTests b d C) A).Nonempty) {p : ℕ}
    (pr : p.Prime) (term : (lucasFibonacciSum (b+d*p)).Prime) : p≤C.sup Int.natAbs ∨ p∣A := by
  by_cases big : C.sup Int.natAbs<p
  · apply Or.inr (exceptional_witness ap ret ?_ none ⟨pr,prime_hits_affine C dp big term⟩)
    intro t ht
    obtain ⟨c,_,rfl⟩ := mem_image.mp ht
    exact one_dvd _
  · exact Or.inl (by omega)

theorem prime_values_require_joint_mass (bv : BombieriVinogradov) {b d : ℕ} (C : Finset ℤ) (dp : 0<d)
    (inf : {p : ℕ | p.Prime ∧ (lucasFibonacciSum (b+d*p)).Prime}.Infinite) :
    0 < mass (affineTests b d C) := by
  let F := affineTests b d C
  have wi : (witnesses F).Infinite := by
    intro fin
    apply inf
    apply ((Set.finite_Iic (C.sup Int.natAbs)).union fin).subset
    intro p h
    by_cases big : C.sup Int.natAbs<p
    · exact Or.inr ⟨h.1,prime_hits_affine C dp big h.2⟩
    · exact Or.inl (show p≤C.sup Int.natAbs by omega)
  obtain ⟨density,occur⟩ := factorial_joint_test bv F (affine_good b dp C)
  exact density.mpr (occur.mp wi)

#print axioms prime_hits_affine
#print axioms affine_obstruction
#print axioms prime_values_require_joint_mass
end
end Arxiv.«2211.10788».SignedPrimeGcd
