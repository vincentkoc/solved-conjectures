import HosoyaCubicLocalDepth
import HosoyaBilateralPrimeFibres

/-! Even for monic cubics at a fixed prime Hosoya value and fixed
stride, no predetermined finite family of moduli decides cofinal prime
acceptance. Each cubic still has its own rejecting modulus. -/
namespace Arxiv.«2211.10788».PrimeFibre
open Polynomial CongruenceClosure AlmostPrimeClosure
open scoped Classical
noncomputable section

def cubicIndex (h p : ℕ) : ℕ := 2+6*((depthCubic h).eval (p:ℤ)).toNat

private theorem cubicIndex_eq (h : ℕ) {p : ℕ} (pp : p.Prime) :
    (cubicIndex h p:ℤ)=2+6*(depthCubic h).eval (p:ℤ) := by
  have non : 0 ≤ (depthCubic h).eval (p:ℤ) := by
    rw [depthCubic_eval]
    apply mul_nonneg (sub_nonneg.mpr (by exact_mod_cast pp.two_le))
    positivity
  simp [cubicIndex,Int.toNat_of_nonneg non]

private theorem five_fibre {w : ℤ} (hit : signed (2+6*w)=5) : w=0 := by
  have bound := signed_index_bound (2+6*w)
  rw [hit] at bound
  have low : -1 ≤ w := by omega
  have top : w ≤ 0 := by omega
  interval_cases w <;> first | rfl | exact False.elim ((by decide +kernel : signed (2+6*(-1:ℤ))≠5) hit)

/-- For each cubic and each excluded integer there is an allowed modulus
with at most finitely many prime hits. The index at the prime two gives
five identically for every member of the family. -/
theorem cubic_rejection (h : ℕ) {E : ℕ} (he : 0 < E) :
    lucasFibonacciSum (cubicIndex h 2)=5 ∧ ∃ m : ℕ, 0 < m ∧ m.Coprime E ∧ ∃ B : ℕ,
      ∀ p : ℕ, B < p → p.Prime → ¬lucasFibonacciSum (cubicIndex h p) ≡ 5 [MOD m] := by
  constructor
  · simpa [cubicIndex,depthCubic_eval] using lucas_fibonacci_sum_two
  have fail : ¬primeTests (depthCubic h) 2 6 E 5 := by
    intro tests
    obtain ⟨w,mem,inter⟩ := (prime_tests_iff_fibre _ 2 (by decide) he 5).mp tests
    have point : signed (2+6*w)=5 := (Finset.mem_filter.mp mem).2
    obtain rfl := five_fibre point
    have all : PrimeIntersective (depthCubic h) := by simpa using inter
    exact depthCubic_bad h (all _ (by positivity))
  unfold primeTests at fail
  push Not at fail
  obtain ⟨m,pos,cop,B,none⟩ := fail
  refine ⟨m,pos,cop,B,fun p big pr hit => none p big pr ?_⟩
  have eq := Int.natCast_modEq_iff.mpr hit
  rw [← signed_nat, cubicIndex_eq h pr] at eq
  exact eq

/-- Any fixed output modulus accepts cofinally many prime inputs for
some member of arbitrarily high precision. Taking a product tests any
prescribed finite family simultaneously. -/
theorem cubic_passes_fixed_modulus {m : ℕ} (mp : 0 < m) (L : ℕ) :
    ∃ h : ℕ, L ≤ h ∧ ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧
      lucasFibonacciSum (cubicIndex h p) ≡ 5 [MOD m] := by
  let : NeZero m := ⟨mp.ne'⟩
  obtain ⟨T,tp,per⟩ := bilateral_period m 2
  let h := max L T
  have big : T < 2^(2*h+2) := (le_max_right _ _).trans_lt
    ((by omega : h ≤ 2*h+2).trans_lt Nat.lt_two_pow_self)
  obtain ⟨x,unit,root⟩ := (depthCubic_test h tp).mpr (Nat.not_dvd_of_pos_of_lt tp big)
  refine ⟨h,le_max_left ..,fun B => ?_⟩
  obtain ⟨p,large,pr,cl⟩ := Nat.forall_exists_prime_gt_and_zmodEq B tp.ne' unit
  have value := (polynomial_congr (depthCubic h) cl).trans (Int.modEq_zero_iff_dvd.mpr root)
  have idx : (cubicIndex h p:ℤ) ≡ 2 [ZMOD T] := by
    rw [cubicIndex_eq h pr]
    simpa using (value.mul_left 6).add_left 2
  have hit := per _ idx
  rw [signed_nat] at hit
  have five : signed 2=5 := by decide +kernel
  rw [five] at hit
  exact ⟨p,large,pr,Int.natCast_modEq_iff.mp hit⟩

#print axioms cubic_rejection
#print axioms cubic_passes_fixed_modulus
end
end Arxiv.«2211.10788».PrimeFibre
