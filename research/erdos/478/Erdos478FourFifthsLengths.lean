import Erdos478PrimeLengthClassBridge
import Erdos478ProportionalEndpointLaw

/-! Concentration of distinct factorial-collision endpoints in the
four-fifths family, with the two analytic inputs displayed explicitly. -/

namespace Erdos478.PrimeLengthSieve
open Filter Finset RootMoments GapVariance BinaryGap BandWeights GapDensity GapSieve GapBands Proportional
open scoped Topology Classical
noncomputable section

def admitted (k : ℕ) : Prop := k % 39060 ∈ primeLengthResidues

def primeFamily (K H : ℕ) : Finset Nat.Primes := (lengths admitted K H).subtype Nat.Prime

theorem prime_family_mem {K H : ℕ} {l : Nat.Primes} :
    l ∈ primeFamily K H ↔ K < l.val ∧ l.val ≤ H ∧ admitted l.val := by
  apply (mem_subtype (a := ⟨l.val, l.property⟩) (p := Nat.Prime) (s := lengths admitted K H)).trans
  simp [lengths, l.property, and_assoc]

theorem prime_family_card (K H : ℕ) : (primeFamily K H).card = (lengths admitted K H).card := by
  change ((lengths admitted K H).subtype Nat.Prime).card = _
  rw [card_subtype, filter_eq_self.mpr (fun _ hi => (mem_filter.mp hi).2.2)]

theorem admitted_second_moment (A : PrimeAverage) (l : Nat.Primes) (h : admitted l.val)
    (large : 5 < l.val) : secondMomentTwo A l :=
  square_mean_of_pair_conjugacy A l
    (local_class_pair_conjugacy l.property large ((residue_membership_iff _).mp h).2)

theorem four_fifths_rate_of_inputs (pit : DegreeOnePrimeIdealTheorem) (mass : countingInput admitted (4/5))
    {H : ℕ → ℕ} {L η A : ℝ} (hL : 1 < L)
    (h : Tendsto (fun K : ℕ => (H K : ℝ) / K) atTop (𝓝 L)) (hη : 0 < η)
    (hA : (4/5) * (L - 1) / η ^ 2 < A) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ X : ℕ in atTop, 1 - A * Proportional.scale K <
      fraction X (family_good K (primeFamily K (H K)) ((4/5) * (L - 1)) η) := by
  apply family_rate pit (fun K => primeFamily K (H K)) _ _ hη hA
  · simpa only [prime_family_card, Proportional.scale, mul_div_assoc] using length_asymptotic mass hL h
  · filter_upwards [eventually_ge_atTop 5] with K hK
    intro l hl
    obtain ⟨lower, _, hh⟩ := prime_family_mem.mp hl
    exact admitted_second_moment _ l hh (by omega)

#print axioms admitted
#print axioms primeFamily
#print axioms prime_family_mem
#print axioms prime_family_card
#print axioms admitted_second_moment
#print axioms four_fifths_rate_of_inputs
end
end Erdos478.PrimeLengthSieve
