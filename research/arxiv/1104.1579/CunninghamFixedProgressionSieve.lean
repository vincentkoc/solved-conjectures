import CunninghamTunedProgressionSieve

/-! The fixed-depth lower and upper bounds use the zero-extra-depth case
of the adjustable progression sieve. -/
namespace CunninghamChain.PrimeModulusSieve
open Finset Filter Real ElliottHalberstamConjecture BrunBlocks PrimeSeedSieve

theorem progression_sieve_bounds (x H J k W : ℕ) (hH : 1 < H) (hkH : 2*k ≤ H)
    (wp : 0 < W) (a : ZMod W) (ha : IsUnit a)
    (away : ∀ q, q.Prime → H < q → W.Coprime q)
    (B : (q : ℕ) → Finset (ZMod q))
    (hB : ∀ q, q.Prime → H < q → (B q).card ≤ k)
    (hu : ∀ q, q.Prime → H < q → ∀ b ∈ B q, IsUnit b)
    (hW : W ≤ level H J) (hx : (level H J)^(truncationLevel k) ≤ x)
    (D : ℝ) (herr : ∀ W : ℕ, 0 < W → ∀ S : Finset (Finset ℕ), S ⊆ x.primesLE.powerset →
      (∀ T ∈ S, (W*(∏ q ∈ T, q))^4 ≤ x) →
      (∑ T ∈ S, (k:ℝ)^T.card * E x (W*(∏ q ∈ T, q))) ≤ D) :
    let m := (x.primeCounting : ℝ) / W.totient
    let density := ∏ q∈bandPrimes H J,(1-((B q).card:ℝ)/q.totient)
    m*(density/2) ≤ ((survivors x H J W a B).card : ℝ)+(J+1)*D ∧
      ((survivors x H J W a B).card : ℝ) ≤ 2*m*density+D := by
  have h := tuned_progression_bounds x H J k W 0 hH hkH wp a ha away B hB hu hW
    (by simpa [tunedLevel,truncationLevel] using hx) D herr
  dsimp only [bandError,pow_one] at h
  refine ⟨?_,?_⟩
  · linarith only [h.1]
  · linarith only [h.2]

theorem progression_sieve_count (x H J k W : ℕ) (hH : 1 < H) (hkH : 2*k ≤ H)
    (wide : 8*k^2 ≤ H) (wp : 0 < W) (a : ZMod W) (ha : IsUnit a)
    (away : ∀ q, q.Prime → H < q → W.Coprime q)
    (B : (q : ℕ) → Finset (ZMod q))
    (hB : ∀ q, q.Prime → H < q → (B q).card ≤ k)
    (hu : ∀ q, q.Prime → H < q → ∀ b ∈ B q, IsUnit b)
    (hW : W ≤ level H J) (hx : (level H J)^(truncationLevel k) ≤ x)
    (D : ℝ) (herr : ∀ W : ℕ, 0 < W → ∀ S : Finset (Finset ℕ), S ⊆ x.primesLE.powerset →
      (∀ T ∈ S, (W*(∏ q ∈ T, q))^4 ≤ x) →
      (∑ T ∈ S, (k:ℝ)^T.card * E x (W*(∏ q ∈ T, q))) ≤ D) :
    ((x.primeCounting : ℝ) / W.totient) *
      (1/4 / (∏ q ∈ x.primesLE,(1-1/(q:ℝ))⁻¹)^k) ≤
        ((survivors x H J W a B).card : ℝ) + (J+1)*D := by
  classical
  have both := (progression_sieve_bounds x H J k W hH hkH wp a ha away B hB hu hW hx D herr).1
  let T := bandPrimes H J
  have zx := (Nat.le_self_pow (show truncationLevel k ≠ 0 by dsimp [truncationLevel];omega)
    (level H J)).trans hx
  have sub : T ⊆ x.primesLE := fun q h => Nat.mem_primesLE.mpr
    ⟨(mem_bandPrimes.mp h).2.2.trans zx,(mem_bandPrimes.mp h).1⟩
  have mass := normalized_product H k x (by omega) wide T sub (fun _ h => (mem_bandPrimes.mp h).2.1)
    (fun q => (B q).card) (fun q h => hB q (mem_bandPrimes.mp h).1 (mem_bandPrimes.mp h).2.1)
  let e := (∏ q ∈ x.primesLE,(1-1/(q:ℝ))⁻¹)^k
  have ep : 0 < e := by
    apply pow_pos
    apply prod_pos
    intro q h
    have p : (1:ℝ) < q := by exact_mod_cast (Nat.prime_of_mem_primesLE h).one_lt
    exact inv_pos.mpr (sub_pos.mpr ((div_lt_one (by linarith)).mpr p))
  have normalized := (div_le_iff₀ ep).mpr mass
  apply le_trans _ both
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change 1/4/e ≤ _
  calc
    _ = (1/2/e)/2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right normalized (by norm_num)

#print axioms progression_sieve_bounds
#print axioms progression_sieve_count
end CunninghamChain.PrimeModulusSieve
