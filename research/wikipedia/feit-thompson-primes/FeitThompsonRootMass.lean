import FeitThompsonExceptionalCount
import FeitThompsonProgressionMertens

/-! # The mean number of forbidden cyclotomic residue classes over primes -/

open Finset Real
namespace FeitThompsonPrimeConjecture.PrimeRows

theorem root_le {p : ℕ} (hp : p.Prime) (ℓ : ℕ) : rootCount p ℓ ≤ p := by
  unfold rootCount
  split <;> first | exact le_rfl | exact hp.one_le

theorem root_sum (p z : ℕ) :
    ∑ ℓ ∈ z.primesLE, (rootCount p ℓ:ℝ)/ℓ =
      discounted {n : ℕ | (n:ZMod 1)=1} z 0+
      (p-1:ℝ)*discounted {n : ℕ | (n:ZMod p)=1} z 0 := by
  classical
  unfold discounted Nat.primesLE Nat.primesBelow
  rw [sum_filter,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro ℓ hl
  have trivialClass : (ℓ:ZMod 1) = 1 := Subsingleton.elim ..
  by_cases prime : ℓ.Prime
  · have cl : (ℓ:ZMod p)=1 ↔ p ∣ ℓ-1 := by
      rw [←Nat.cast_one,ZMod.natCast_eq_natCast_iff]
      exact ⟨fun h => (Nat.modEq_iff_dvd' prime.one_le).mp h.symm,
        fun h => ((Nat.modEq_iff_dvd' prime.one_le).mpr h).symm⟩
    by_cases d : p ∣ ℓ-1
    · simp [prime,rootCount,d,trivialClass,cl.mpr d,rpow_neg (Nat.cast_nonneg ℓ),div_eq_mul_inv]
      <;> ring
    · simp [prime,rootCount,d,trivialClass,mt cl.mp d,rpow_neg (Nat.cast_nonneg ℓ),div_eq_mul_inv]
  · simp [prime]

theorem omitted_local_cost {p : ℕ} (hp : p.Prime) (z : ℕ) :
    ∑ ℓ ∈ z.primesLE, (rootCount p ℓ:ℝ)/ℓ ≤
      ∑ ℓ ∈ auxPrimes p z, (rootCount p ℓ:ℝ)/ℓ + (2*p+1:ℕ)*(p:ℝ) := by
  let P := z.primesLE
  let big := auxPrimes p z
  have hsub : big ⊆ P := filter_subset ..
  have split := sum_sdiff hsub (f:=fun ℓ => (rootCount p ℓ:ℝ)/ℓ)
  have inc : P \ big ⊆ range (2*p+1) := by
    intro ℓ h
    obtain ⟨pr,out⟩ := mem_sdiff.mp h
    have sm : ¬2*p<ℓ := fun h => out (mem_filter.mpr ⟨pr,h⟩)
    exact mem_range.mpr (by omega)
  have term (ℓ : ℕ) (h : ℓ∈P \ big) : (rootCount p ℓ:ℝ)/ℓ ≤ p := by
    have pr := Nat.prime_of_mem_primesLE (mem_sdiff.mp h).1
    exact (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast pr.one_le)).trans
      (by exact_mod_cast root_le hp ℓ)
  have e := (sum_le_sum term).trans (sum_le_sum_of_subset_of_nonneg inc
    (fun ℓ _ _ => Nat.cast_nonneg (α:=ℝ) p))
  simp only [sum_const,card_range,nsmul_eq_mul] at e
  change ∑ ℓ ∈ P, (rootCount p ℓ:ℝ)/ℓ ≤ ∑ ℓ ∈ big, (rootCount p ℓ:ℝ)/ℓ + _
  linarith

theorem logarithmic_root_mass {p : ℕ} (hp : p.Prime) :
    ∃ C : ℝ, 0≤C ∧ ∀ z : ℕ, 1≤log (z:ℝ) →
      2*log (log z)-C ≤ ∑ ℓ ∈ auxPrimes p z, (rootCount p ℓ:ℝ)/ℓ := by
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨A,ap,all⟩ := progression_mertens_lower (1:ZMod 1) isUnit_one
  obtain ⟨B,bp,res⟩ := progression_mertens_lower (1:ZMod p) isUnit_one
  have one : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  let k := (p:ℝ)-1
  have kpos : 0<k := sub_pos.mpr one
  refine ⟨A+k*B+(2*p+1:ℕ)*(p:ℝ),by positivity,?_⟩
  intro z hz
  have h := all z hz
  simp only [Nat.totient_one,Nat.cast_one,inv_one,one_mul] at h
  have r := res z hz
  rw [Nat.totient_prime hp,Nat.cast_sub hp.one_le,Nat.cast_one] at r
  change k⁻¹*log (log z)-B ≤ _ at r
  have mult := mul_le_mul_of_nonneg_left r kpos.le
  rw [mul_sub,←mul_assoc,mul_inv_cancel₀ kpos.ne',one_mul] at mult
  have total := root_sum p z
  have omitted := omitted_local_cost hp z
  change _ = _+k*_ at total
  linarith only [h,mult,total,omitted]

end FeitThompsonPrimeConjecture.PrimeRows

#print axioms FeitThompsonPrimeConjecture.PrimeRows.root_sum
#print axioms FeitThompsonPrimeConjecture.PrimeRows.omitted_local_cost
#print axioms FeitThompsonPrimeConjecture.PrimeRows.logarithmic_root_mass
