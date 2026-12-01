import Erdos478JointRencontresFrequencies
import Erdos478OrderedGapWindows
import Erdos478RelativePrimeShortfalls

/-! One cutoff for every family left after observing the fourteen counts. -/

namespace Erdos478.DiscriminantCharacters
open Finset Filter Topology GapDensity GapSieve GapBands StoppedGaps SolvableConditioning
  SplittingDensity
open scoped Classical
noncomputable section

def primeAt (i : Fin 14) : Nat.Primes := ⟨lengthAt i,(length_conditions i).1⟩

theorem primeAt_injective : Function.Injective primeAt := by
  have h : ∀ i j : Fin 14, lengthAt i=lengthAt j → i=j := by decide +kernel
  exact fun i j hij ↦ h i j (congrArg Subtype.val hij)

/-- Distinct upper factorial indices witnessed by the retained gap lengths. -/
def upperIndices (s : Finset (Fin 14)) (p : ℕ) := joined (s.image primeAt) p

theorem all_retained_sums : ∃ B : ℕ, ∀ p>B, p.Prime → ∀ s : Finset (Fin 14),
    (upperIndices s p).card=∑ i∈s,(endpoints (lengthAt i) p).card := by
  obtain ⟨B,hB⟩ := all_subfamilies_exact (univ.image primeAt)
  refine ⟨B,fun p hp pp s ↦ ?_⟩
  rw [upperIndices,hB p hp pp _ (image_subset_image (subset_univ s)),
    sum_image (fun _ _ _ _ hij ↦ primeAt_injective hij)]
  rfl

/-- All observed subfamily counts can be tested together, including tests
in which the retained set is chosen after seeing the collisions. -/
theorem retained_law (pit : DegreeOnePrimeIdealTheorem) (E : (Finset (Fin 14) → ℕ) → Prop) :
    Tendsto (fun X ↦ fraction X (fun p ↦ E (fun s ↦ (upperIndices s p).card))) atTop
      (𝓝 (jointMean (fun b ↦ E (fun s ↦ ∑ i∈s,b i)))) := by
  obtain ⟨B,hB⟩ := all_retained_sums
  have hd := joint_law pit (fun b ↦ E (fun s ↦ ∑ i∈s,b i))
  have diff := finite_change_fraction pit (fun p ↦ E (fun s ↦ (upperIndices s p).card))
    (fun p ↦ E (fun s ↦ ∑ i∈s,(endpoints (lengthAt i) p).card)) B (fun p hp pp ↦ by
      rw [show (fun s ↦ (upperIndices s p).card) = _ from funext (hB p hp pp)])
  simpa only [sub_add_cancel,zero_add] using diff.add hd

/-- Every retained family witnesses a lower bound for the canonical deficit.
The frequency below is sharp for the witnesses surviving every allowed deletion. -/
theorem robust_deficit (pit : DegreeOnePrimeIdealTheorem) (h D : ℕ) (hh : h≤14)
    {ε : ℝ} (pos : 0<ε) :
    ∀ᶠ X : ℕ in atTop, jointMean (fun b ↦ ∀ s : Finset (Fin 14),h≤s.card → D≤∑ i∈s,b i)-ε <
      fraction X (fun p ↦ ((Ico 1 p).image (fun j ↦ j.factorial%p)).card+D≤p-1) := by
  let E (v : Finset (Fin 14) → ℕ) := ∀ s : Finset (Fin 14),h≤s.card → D≤v s
  have lim := retained_law pit E
  filter_upwards [lim.eventually_const_lt (show jointMean (fun b ↦ E (fun s ↦ ∑ i∈s,b i))-ε <
      jointMean (fun b ↦ E (fun s ↦ ∑ i∈s,b i)) by linarith)] with X hx
  refine hx.trans_le (fraction_mono_on X (fun p _ good ↦ ?_))
  have hl : D≤(upperIndices univ p).card := good univ (by simpa using hh)
  exact (Nat.add_le_add_left hl _).trans (joined_deficit (univ.image primeAt) p)

#print axioms primeAt_injective
#print axioms all_retained_sums
#print axioms retained_law
#print axioms robust_deficit
end
end Erdos478.DiscriminantCharacters
