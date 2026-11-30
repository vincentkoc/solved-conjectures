import Erdos478PrimeSieveSoundness
import Erdos478ProportionalEndpointLaw

/-! The certified prime gap lengths each have second root moment two.
Ordinary endpoint concentration on this family uses the displayed analytic inputs. -/

namespace Erdos478.PrimeLengthSieve
open Filter Finset RootMoments GapVariance BinaryGap BandWeights GapDensity GapSieve GapBands Proportional
open scoped Topology Classical
noncomputable section

def certifiedFamily (K H : ℕ) : Finset Nat.Primes := (lengths digitCertified K H).subtype Nat.Prime

theorem certified_family_mem {K H : ℕ} {l : Nat.Primes} :
    l∈certifiedFamily K H ↔ K<l.val ∧ l.val≤H ∧ digitCertified l.val := by
  apply (mem_subtype (a := ⟨l.val,l.property⟩) (p := Nat.Prime) (s := lengths digitCertified K H)).trans
  simp [lengths,l.property,and_assoc]

theorem certified_family_card (K H : ℕ) : (certifiedFamily K H).card=(lengths digitCertified K H).card := by
  change ((lengths digitCertified K H).subtype Nat.Prime).card=_
  rw [card_subtype,filter_eq_self.mpr (fun _ h => (mem_filter.mp h).2.2)]

theorem certified_second_moment (A : PrimeAverage) (l : Nat.Primes) (h : digitCertified l.val) :
    secondMomentTwo A l := square_mean_of_pair_conjugacy A l (certified_gap_pair_conjugacy l.property h)

theorem density_one_rate_of_inputs (pit : DegreeOnePrimeIdealTheorem) (mass : countingInput digitCertified 1)
    {H : ℕ → ℕ} {L η A : ℝ} (hL : 1<L)
    (h : Tendsto (fun K : ℕ => (H K:ℝ)/K) atTop (𝓝 L)) (hη : 0<η)
    (hA : (L-1)/η^2<A) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ X : ℕ in atTop, 1-A*Proportional.scale K <
      fraction X (family_good K (certifiedFamily K (H K)) (L-1) η) := by
  apply family_rate pit (fun K => certifiedFamily K (H K)) _ _ hη hA
  · simpa only [certified_family_card,Proportional.scale,mul_div_assoc,one_mul] using length_asymptotic mass hL h
  · exact Eventually.of_forall fun _ l hl => certified_second_moment _ l (certified_family_mem.mp hl).2.2

#print axioms certifiedFamily
#print axioms certified_family_mem
#print axioms certified_family_card
#print axioms certified_second_moment
#print axioms density_one_rate_of_inputs
end
end Erdos478.PrimeLengthSieve
