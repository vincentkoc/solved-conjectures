import Erdos478GapWordDensities
import Erdos478UniformProfileWindows

/-! # A growing canonical factorial-image deficit inside each prescribed gap word -/

namespace Erdos478.CollisionPatterns
open Finset Filter Topology Real BinaryGap FirstCollision LocalWitness GapSieve GapDensity FrobeniusBands BandWeights
open scoped Classical
noncomputable section

/-- Relative prime frequency inside a given word. Every counted new hit uses an
actual pair in the positive factorial interval, and certifies a missing residue. -/
def wordWindow (X J H : ℕ) (s : Finset ℕ) (want : ℕ → Bool) (θ : ℝ) :=
  fraction X (fun p =>
    let u := GapSieve.hits (family J H) p
    realizesWord s want p ∧ θ≤(u.card:ℝ) ∧
      ((Ico 1 p).image (fun i => i.factorial%p)).card+u.card≤p-1) / fraction X (realizesWord s want)

theorem all_word_windows (pit : DegreeOnePrimeIdealTheorem) (input : countingInput broad (1/3))
    {H : ℕ → ℕ} {L b z A : ℝ} (hL : 1<L) (hw : Tendsto (fun K : ℕ => (H K:ℝ)/K) atTop (𝓝 L))
    (hz : 0<z) (hz' : z≤1) (hA : A<b*log z-(L-1)/3*log ((1+z)/2)) :
    ∀ᶠ J : ℕ in atTop, ∀ᶠ X : ℕ in atTop, ∀ s⊆Icc 2 J, (∀ l∈s, l.Prime) →
      ∀ want : ℕ → Bool, (∀ l∈s, want l=false → broad l ∧ 3<l) →
      1-exp (-A*J/log J)<wordWindow X J (H J) s want (b*J/log J) := by
  filter_upwards [uniform_window_of_inputs pit input hL hw hz hz' hA] with J win
  filter_upwards [win] with X all
  intro s inside prime want absent
  have eq : realizes (short J) (wordTest J s want)=realizesWord s want := by
    funext p
    exact propext ((fits_extend inside want (fun k => (SplittingDensity.endpoints k p).card)).trans
      (matches_iff s want p).symm)
  have bound := all (wordTest J s want) (word_positive inside prime want absent)
  simpa only [profileWindow,eq,wordWindow] using bound

theorem dyadic_word_deficit (pit : DegreeOnePrimeIdealTheorem) (input : countingInput broad (1/3)) {A : ℝ}
    (hA : A<log (32/27)/9) :
    ∀ᶠ J : ℕ in atTop, ∀ᶠ X : ℕ in atTop, ∀ s⊆Icc 2 J, (∀ l∈s, l.Prime) →
      ∀ want : ℕ → Bool, (∀ l∈s, want l=false → broad l ∧ 3<l) →
      1-exp (-A*J/log J)<wordWindow X J (2*J) s want ((1/9:ℝ)*J/log J) := by
  refine all_word_windows pit input (H:=fun J => 2*J) (L:=2) (b:=1/9) (z:=1/2)
    (by norm_num) ?_ (by norm_num) (by norm_num) ?_
  · apply (tendsto_const_nhds (x:=(2:ℝ))).congr'
    filter_upwards [eventually_gt_atTop 0] with J pos
    push_cast
    field_simp
  · have rate : log (32/27)/9=(1/9)*log (1/2)-(2-1)/3*log ((1+1/2)/2) := by
      rw [show (32/27:ℝ)=(1/2)/(3/4)^3 by norm_num,log_div (by norm_num) (by norm_num),
        log_pow,show ((1+1/2)/2:ℝ)=3/4 by norm_num]
      ring
    exact rate ▸ hA

#print axioms all_word_windows
#print axioms dyadic_word_deficit
end
end Erdos478.CollisionPatterns
