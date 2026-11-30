import Erdos478PrimeSieveSoundness
import Erdos478RelativeGapPairs

/-! Prime gap lengths admitting a fixed-point-free Galois element whose order
does not divide the length. A prime-square digit or the previous binary
criterion gives such an element. -/

namespace Erdos478.StoppedGaps
open Polynomial NumberField Ideal BinaryGap PrimeLengthSieve
noncomputable section
attribute [local instance] Int.ideal_span_isMaximal_of_prime

def obstructed (k : ℕ) : Prop :=
  ∃ σ : (rationalGap k).Gal,
    (∀ x : (rationalGap k).rootSet (rationalGap k).SplittingField, σ (x : _) ≠ x) ∧ σ^k ≠ 1

theorem obstructed_of_residue {k q : ℕ} (hk : k.Prime) [Fact q.Prime]
    (bound : q ≤ k) (ob : residueObstruction q k) : obstructed k := by
  let F := rationalGap k
  let K := F.SplittingField
  let : NumberField K := ⟨⟩
  let : Normal ℚ K := SplittingField.instNormal F
  let : IsGalois ℚ K := { to_isSeparable := inferInstance, to_normal := SplittingField.instNormal F }
  let P : Ideal ℤ := span {(q : ℤ)}
  let : P.IsMaximal := Int.ideal_span_isMaximal_of_prime q
  obtain ⟨J, hm, hc⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 K) P
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective ℤ (𝓞 K))]; exact bot_le)
  let : J.IsMaximal := hm
  let : J.LiesOver P := ⟨hc.symm⟩
  obtain ⟨σ, lift⟩ := LocalWitness.residue_lift K q J
  have split : (descPochhammer K k - 1).Splits := by
    have h : ((descPochhammer ℚ k - 1).map (algebraMap ℚ K)).Splits := SplittingField.splits F
    simpa using h
  exact ⟨σ, rootless_lift bound J σ lift, lift_power_obstruction ob hk.pos split J σ lift⟩

theorem digit_obstructed {k : ℕ} (hk : k.Prime) (cert : digitCertified k) : obstructed k := by
  obtain ⟨q, prime, large, less, digit⟩ := cert
  let : Fact q.Prime := ⟨prime⟩
  exact obstructed_of_residue hk less.le (prime_digit_has_obstruction large hk less digit)

theorem binary_obstructed {k : ℕ} (hk : k.Prime) (h : broad k) (large : 3 < k) :
    obstructed k := broad_derangement hk h large

#print axioms obstructed
#print axioms obstructed_of_residue
#print axioms digit_obstructed
#print axioms binary_obstructed
end
end Erdos478.StoppedGaps
