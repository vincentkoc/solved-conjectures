import EllipticIndexAmplification
import EllipticIndexConcentration

/-! Prime-factor counts of the original integer terms in translated intervals. -/

open Finset Real Filter
open scoped Topology Classical

namespace EllipticDivisibilitySequence.PrimitiveFactorCount

/-- Offsets for which the original term has fewer distinct prime factors than the threshold. -/
noncomputable def fewTerms (W : ℤ → ℤ) (A H : ℕ) (c : ℝ) : Finset ℕ :=
  (range H).filter fun i => (((W (↑(A + i + 1 : ℕ) : ℤ)).natAbs.primeFactors.card : ℝ) <
    (log H) ^ c)

private theorem threshold {c : ℝ} (hl : c < log 2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ B : ℕ, ∀ᶠ H : ℕ in atTop,
      ((B : ℝ) + 1) * (log H) ^ c ≤ (2 : ℝ) ^ ((1 - ε) * log (log H)) := by
  let ε := (log 2 - c) / (2 * log 2)
  have hp : 0 < log 2 := log_pos (by norm_num)
  have he : 0 < ε := div_pos (sub_pos.mpr hl) (by positivity)
  have hδ : (1 - ε) * log 2 - c = (log 2 - c) / 2 := by
    dsimp [ε]; field_simp; ring
  have hd : 0 < (1 - ε) * log 2 - c := by linarith
  refine ⟨ε, he, fun B => ?_⟩
  have ht : Tendsto (fun H : ℕ => log (log (H : ℝ))) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_log_atTop).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (log ((B : ℝ) + 1) / ((1 - ε) * log 2 - c)),
    eventually_ge_atTop 2] with H h hH
  have hlog : 0 < log H := log_pos (by exact_mod_cast (show 1 < H by omega))
  rw [Real.rpow_def_of_pos hlog, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  conv_lhs => lhs; rw [← exp_log (by positivity : 0 < (B : ℝ) + 1)]
  rw [← exp_add, exp_le_exp]
  have hh := (div_le_iff₀ hd).mp h
  linarith only [hh]

/-- A translated bound uniform in the starting index. The constant depends only on
the exponent; the onset can depend on the sequence and its primitive-divisor supply. -/
theorem translated_loss (c : ℝ) (hc : 0 ≤ c) (hl : c < log 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ W : ℤ → ℤ, IsNonsingularEDS W →
      (∀ n : ℤ, n ≠ 0 → W n ≠ 0) →
      (∀ᶠ d : ℕ in atTop, HasPrimitivePrimeDivisor W d) →
      ∀ᶠ H : ℕ in atTop, ∀ A : ℕ,
        ((fewTerms W A H c).card : ℝ) * log (log H) ≤ C * H := by
  obtain ⟨ε, hε, cmp⟩ := threshold hl
  refine ⟨28 / ε^2, by positivity, ?_⟩
  intro W ns nz primitive
  obtain ⟨B, bound⟩ := original_factor_bound ns nz primitive
  have ht : Tendsto (fun H : ℕ => log (H : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [cmp B, index_variance_loss hε, ht.eventually_ge_atTop 1] with H cut loss hH A
  have one : 1 ≤ (log H) ^ c := Real.one_le_rpow hH hc
  have sub : fewTerms W A H c ⊆ fewIndices A H ((1 - ε) * log (log H)) := by
    intro i hi
    obtain ⟨mem, few⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨mem, ?_⟩
    by_contra! many
    let n := A + i + 1
    have amp := bound n (by dsimp [n]; omega)
    have ar : (2 : ℝ) ^ n.primeFactors.card ≤
        ((W n).natAbs.primeFactors.card : ℝ) + B := by exact_mod_cast amp
    have mono := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) many.le
    rw [Real.rpow_natCast] at mono
    change ((W n).natAbs.primeFactors.card : ℝ) < (log H) ^ c at few
    change _ ≤ (2 : ℝ) ^ n.primeFactors.card at mono
    have hB := mul_le_mul_of_nonneg_left one (Nat.cast_nonneg B)
    linarith only [few, ar, mono, cut, hB]
  have hcard : ((fewTerms W A H c).card : ℝ) ≤ (fewIndices A H ((1-ε)*log (log H))).card :=
    by exact_mod_cast card_le_card sub
  exact (mul_le_mul_of_nonneg_right hcard (Real.log_nonneg hH)).trans (loss A)

theorem translated_density (W : ℤ → ℤ) (hW : IsNonsingularEDS W)
    (nz : ∀ n : ℤ, n ≠ 0 → W n ≠ 0)
    (primitive : ∀ᶠ d : ℕ in atTop, HasPrimitivePrimeDivisor W d)
    (c : ℝ) (hc : 0 ≤ c) (hl : c < log 2) (A : ℕ → ℕ) :
    Tendsto (fun H : ℕ => ((fewTerms W (A H) H c).card : ℝ) / H) atTop (𝓝 0) := by
  obtain ⟨C, _, bd⟩ := translated_loss c hc hl
  have ht : Tendsto (fun H : ℕ => log (log (H : ℝ))) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_log_atTop).comp tendsto_natCast_atTop_atTop
  apply squeeze_zero' (Eventually.of_forall fun H => by positivity) _ (ht.const_div_atTop C)
  filter_upwards [bd W hW nz primitive, ht.eventually_ge_atTop 1, eventually_ge_atTop 1]
    with H h hL hH
  have hp : 0 < (H : ℝ) := by exact_mod_cast hH
  apply (div_le_div_iff₀ hp (by linarith : 0 < log (log H))).mpr
  exact h (A H)

theorem source_prime_terms :
    (type_of% @einsiedler_everest_ward_finite_primes) =
      (∀ W : ℤ → ℤ, IsNonsingularEDS W → (∀ n : ℤ, n ≠ 0 → W n ≠ 0) →
        {n : ℕ | 1 ≤ n ∧ (W n).natAbs.Prime}.Finite) := rfl

theorem source_silverman :
    (type_of% @silverman_eds_primitive_prime_divisors) =
      (∀ W : ℤ → ℤ, IsNonsingularEDS W → (∀ n : ℤ, n ≠ 0 → W n ≠ 0) →
        ∀ᶠ d : ℕ in atTop, HasPrimitivePrimeDivisor W d) := rfl

/-- The exact pinned Silverman statement supplies the only sequence-specific input. -/
theorem of_silverman (s : type_of% @silverman_eds_primitive_prime_divisors)
    (c : ℝ) (hc : 0 ≤ c) (hl : c < log 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ W : ℤ → ℤ, IsNonsingularEDS W →
      (∀ n : ℤ, n ≠ 0 → W n ≠ 0) →
      ∀ᶠ H : ℕ in atTop, ∀ A : ℕ,
        ((fewTerms W A H c).card : ℝ) * log (log H) ≤ C * H := by
  obtain ⟨C, hC, h⟩ := translated_loss c hc hl
  exact ⟨C, hC, fun W hW nz => h W hW nz (s W hW nz)⟩

#print axioms EllipticDivisibilitySequence.PrimitiveFactorCount.source_prime_terms
#print axioms EllipticDivisibilitySequence.PrimitiveFactorCount.source_silverman
#print axioms EllipticDivisibilitySequence.PrimitiveFactorCount.of_silverman

#print axioms EllipticDivisibilitySequence.PrimitiveFactorCount.translated_loss
#print axioms EllipticDivisibilitySequence.PrimitiveFactorCount.translated_density

end EllipticDivisibilitySequence.PrimitiveFactorCount
