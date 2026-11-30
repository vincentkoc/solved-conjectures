import FormalConjectures.Wikipedia.QuasiperfectNumbers

/-! # Counting integers supported on the primes of a fixed divisor -/

open Finset Nat

namespace QuasiperfectNumbers.DivisorSpacing

/-- Reduce the exponents modulo k. The remaining factor divides d^k whenever
all the prime factors of the input divide d. -/
theorem support_power_split {e d k : ℕ} (he : e ≠ 0) (hd : d ≠ 0) (hk : 0 < k)
    (hs : e.primeFactors ⊆ d.primeFactors) :
    ∃ u v : ℕ, e = u^k*v ∧ v ∣ d^k := by
  let u := ∏ p ∈ e.primeFactors, p^(e.factorization p / k)
  let v := ∏ p ∈ e.primeFactors, p^(e.factorization p % k)
  refine ⟨u,v,?_,?_⟩
  · dsimp [u,v]
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization he]
    apply Finset.prod_congr rfl
    intro p hp
    rw [← pow_mul, ← pow_add, Nat.div_add_mod']
  · apply dvd_trans _ (pow_dvd_pow_of_dvd ((Nat.prod_primeFactors_dvd_iff hd).2 hs) k)
    dsimp [v]
    rw [← Finset.prod_pow]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun p _ ↦ pow_dvd_pow p (Nat.mod_lt _ hk).le

/-- An explicit count at a k-th-power cutoff in terms of a divisor count. -/
theorem support_count (U d k : ℕ) (hd : d ≠ 0) (hk : 0 < k) :
    ((Finset.Icc 1 (U^k)).filter (fun e ↦ e.primeFactors ⊆ d.primeFactors)).card ≤
      (U+1)*(d^k).divisors.card := by
  classical
  apply le_trans (b := ((Finset.range (U+1)) ×ˢ (d^k).divisors).card)
  · apply le_trans (Finset.card_le_card (t := ((Finset.range (U+1)) ×ˢ (d^k).divisors).image
      (fun uv : ℕ × ℕ ↦ uv.1^k*uv.2)) ?_) (Finset.card_image_le)
    intro e he
    obtain ⟨he,hs⟩ := Finset.mem_filter.mp he
    obtain ⟨he0,heU⟩ := Finset.mem_Icc.mp he
    obtain ⟨u,v,huv,hv⟩ := support_power_split (by omega) hd hk hs
    have hv0 := Nat.pos_of_dvd_of_pos hv (pow_pos (Nat.pos_of_ne_zero hd) k)
    have hle : u^k ≤ U^k := (Nat.le_mul_of_pos_right _ hv0).trans (huv ▸ heU)
    exact Finset.mem_image.mpr ⟨(u,v), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.pow_le_pow_iff_left hk.ne').mp hle)),
        Nat.mem_divisors.mpr ⟨hv,pow_ne_zero _ hd⟩⟩, huv.symm⟩
  · simp

end QuasiperfectNumbers.DivisorSpacing

#print axioms QuasiperfectNumbers.DivisorSpacing.support_power_split
#print axioms QuasiperfectNumbers.DivisorSpacing.support_count
