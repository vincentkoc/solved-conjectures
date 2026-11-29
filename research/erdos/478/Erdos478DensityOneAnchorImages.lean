import Erdos478SquareRootAnchorMeans
import Erdos478OrdinaryPrimeTolerance
import Erdos478PrimeFractionTransfer

/-! Energy, relative deficit and literal injectivity on the same ordinary density-one set of primes. -/
namespace Erdos478.AnchoredMass
open Finset Real Filter Topology EndpointSpacing PrimeSpacing MaximalWindows WindowAverage LocalSpacing
noncomputable section

def WindowGuarantee (p a H : ℕ) (e : ℝ) : Prop :=
  (pairEnergy p a H:ℝ)≤e*H ∧
  ((H+1-((Icc a (a+H)).image (fun n => n.factorial%p)).card:ℕ):ℝ)/((H:ℝ)+1)≤e*H/((H:ℝ)+1) ∧
  (e*H<1 → Set.InjOn (fun n : ℕ => n.factorial%p) (↑(Icc a (a+H)):Set ℕ))

def AccurateAnchors (p T Q : ℕ) (e : ℝ) :=
  ∀ a H : ℕ,0<a → a+H<p → HasAnchor p a H T Q → WindowGuarantee p a H e

theorem accurate_of_worst {p T Q : ℕ} {e : ℝ} (bound : worstEnergy p T Q≤e) : AccurateAnchors p T Q e := by
  intro a H ha ep lift
  have energy : (pairEnergy p a H:ℝ)≤e*H := by
    by_cases hh : 0<H
    · exact (div_le_iff₀ (Nat.cast_pos.mpr hh)).mp ((ratio_le_worst ha ep lift).trans bound)
    · simp [show H=0 by omega,pairEnergy]
  have size := loss_le_energy p a H
  change H+1-(windowValues p a H).card≤pairEnergy p a H at size
  have deficit : ((H+1-(windowValues p a H).card:ℕ):ℝ)≤e*H := (Nat.cast_le.mpr size).trans energy
  refine ⟨energy,div_le_div_of_nonneg_right deficit (by positivity),?_⟩
  intro short
  have lt : H+1-(windowValues p a H).card<1 := by exact_mod_cast deficit.trans_lt short
  apply card_image_iff.mp
  have card : (Icc a (a+H)).card=H+1 := by rw [Nat.card_Icc];omega
  have upper : (windowValues p a H).card≤H+1 := card_image_le.trans card.le
  change (windowValues p a H).card=_
  rw [card];omega

def DensityGuarantee (T Q : ℕ→ℕ) := ∃ τ : ℕ→ℝ,Antitone τ ∧ (∀ p,0<τ p) ∧
  Tendsto τ atTop (𝓝 0) ∧ Tendsto (fun X => primeFraction X
    (fun p => AccurateAnchors p (T p) (Q p) (τ p))) atTop (𝓝 1)

theorem density_of_mean {T Q : ℕ→ℕ}
    (mean : Tendsto (fun X : ℕ => primeMean X (fun p => worstEnergy p (T p) (Q p))) atTop (𝓝 0)) :
    DensityGuarantee T Q := by
  let f p := worstEnergy p (T p) (Q p)
  let g p := min 1 (f p)
  have gn (p : ℕ) : 0≤g p := le_min zero_le_one (worst_nonneg ..)
  have dec : Tendsto (fun X => primeMean X g) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => mean_nonneg (fun p _ => gn p)) _ mean
    intro X
    exact div_le_div_of_nonneg_right (sum_le_sum (fun p _ => min_le_right 1 (f p))) (Nat.cast_nonneg _)
  obtain ⟨τ,anti,pos,lim,good⟩ := ordinary_good_set g gn (fun p => min_le_left 1 (f p)) dec
  refine ⟨τ,anti,pos,lim,eventual_prime_fraction good ?_⟩
  filter_upwards [lim.eventually_lt_const (by norm_num : (0:ℝ)<1)] with p small
  intro _ gBound
  exact accurate_of_worst ((min_le_iff.mp gBound).resolve_left (not_le_of_gt small))

#print axioms WindowGuarantee
#print axioms AccurateAnchors
#print axioms accurate_of_worst
#print axioms DensityGuarantee
#print axioms density_of_mean
end
end Erdos478.AnchoredMass
