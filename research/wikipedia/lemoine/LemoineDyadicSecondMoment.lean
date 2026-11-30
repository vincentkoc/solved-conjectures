import LemoineCorrectionMoment

/-! # The upper second moment of the prime-pair sieve on a dyadic interval -/

open Finset Real
namespace Lemoine.RepresentationCounts

theorem excluded_bound {n z : ℕ} (hn : 0<n) :
    (∏ p ∈ excluded n z,inverseFactor p) ≤ 3*correction n := by
  let small : Finset ℕ := {2,3}
  have pr {p : ℕ} (h : p ∈ small ∪ n.primeFactors) : p.Prime := by
    rcases mem_union.mp h with h|h
    · simp only [small,mem_insert,mem_singleton] at h
      rcases h with rfl|rfl <;> decide
    · exact Nat.prime_of_mem_primeFactors h
  have sub : excluded n z ⊆ small ∪ n.primeFactors := by
    intro p hp
    obtain ⟨mem,h|h⟩ := mem_filter.mp hp
    · have prime := Nat.prime_of_mem_primesLE mem
      apply mem_union_left
      change p ∈ ({2,3}:Finset ℕ)
      have two := prime.two_le
      interval_cases p <;> first | decide | exact False.elim ((by decide : ¬Nat.Prime 4) prime)
    · exact mem_union_right _ (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE mem,h,hn.ne'⟩)
  have each {p : ℕ} (hp : p ∈ small ∪ n.primeFactors) := (inverseFactor_bounds (pr hp)).1
  have non := prod_nonneg (fun p hp ↦ (zero_le_one.trans (each hp)) :
    ∀ p ∈ small ∪ n.primeFactors,0 ≤ inverseFactor p)
  have inter : 1 ≤ ∏ p ∈ small ∩ n.primeFactors,inverseFactor p :=
    one_le_prod (fun p hp ↦ each (mem_union_left _ (mem_inter.mp hp).1))
  have cmp := prod_le_prod_of_subset_of_one_le sub (fun p hp ↦ zero_le_one.trans (each (sub hp)))
    (fun p hp _ ↦ each hp)
  apply cmp.trans
  calc
    _ ≤ (∏ p ∈ small ∪ n.primeFactors,inverseFactor p)*(∏ p ∈ small ∩ n.primeFactors,inverseFactor p) := le_mul_of_one_le_right non inter
    _ = (∏ p ∈ small,inverseFactor p)*(∏ p ∈ n.primeFactors,inverseFactor p) := prod_union_inter ..
    _ = _ := by norm_num [small,inverseFactor,correction]

/-- At any admissible sieve level the sum of squared large-prime
representation counts has the expected fourth-power logarithm in the denominator. -/
theorem dyadic_second_moment (X z : ℕ) (xpos : 0<X) (hz : 1<z) (size : (z^8)^4 ≤ X) :
    ∑ n ∈ Ioc X (2*X), (((largeWitnesses n z).card:ℝ)*(log ((z:ℝ)+1))^2)^2 ≤
      2*162^2*exp 30*(X:ℝ)^3 := by
  let c := (162*(X:ℝ))^2
  have each (n : ℕ) (hn : n ∈ Ioc X (2*X)) :
      (((largeWitnesses n z).card:ℝ)*(log ((z:ℝ)+1))^2)^2 ≤ c*correction n^4 := by
    obtain ⟨lo,hi⟩ := mem_Ioc.mp hn
    have pos : 0<n := xpos.trans lo
    have s := finite_upper n z hz (size.trans (by omega))
    have ep : 0 ≤ ∏ p ∈ excluded n z,inverseFactor p :=
      prod_nonneg fun p hp ↦ zero_le_one.trans
        (inverseFactor_bounds (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1)).1
    have mult := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ep (excluded_bound (z:=z) pos) 2)
      (by norm_num : (0:ℝ)≤6)
    have cmp := mul_le_mul mult (show (n:ℝ)+1 ≤ 3*(X:ℝ) by exact_mod_cast (by omega : n+1≤3*X))
      (by positivity) (by positivity)
    have sq := pow_le_pow_left₀ (by positivity) (s.trans cmp) 2
    apply sq.trans_eq
    dsimp [c]; ring
  have s := sum_le_sum each
  rw [←mul_sum] at s
  have sub : Ioc X (2*X) ⊆ Ioc 0 (2*X) := fun n h ↦ mem_Ioc.mpr
    ⟨xpos.trans (mem_Ioc.mp h).1,(mem_Ioc.mp h).2⟩
  have all := (sum_le_sum_of_subset_of_nonneg sub (fun n _ _ ↦ by positivity :
    ∀ n ∈ Ioc 0 (2*X), n ∉ Ioc X (2*X) → 0≤correction n^4)).trans (correction_moment (2*X))
  apply (s.trans (mul_le_mul_of_nonneg_left all (sq_nonneg _))).trans_eq
  dsimp [c]; push_cast; ring

end Lemoine.RepresentationCounts

#print axioms Lemoine.RepresentationCounts.excluded_bound
#print axioms Lemoine.RepresentationCounts.dyadic_second_moment
