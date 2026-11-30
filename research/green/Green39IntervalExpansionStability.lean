import Green39UnrestrictedIntervalExpansion
import Green39HalfLengthTest
import Green39NestedDilation
import Green39CanonicalErodedCover

/-! # Boundedly many cyclic runs for every near-minimising thickening -/

open Finset Filter Topology Real Green39PrimeAffineThreshold Green39PrimeGapIntensity
open Green39PrimeDirectionTails Green39ProgressionErosion Green39IndependentSliceProbability
open Green39SliceExtensions Green39UnrestrictedIntervalExpansion Green39HalfLengthTest
open scoped Pointwise Classical

namespace Green39IntervalExpansionStability

def crowded {p : ℕ} [NeZero p] (k m R : ℕ) (A : Finset (ZMod p)) : Prop :=
  ∃ (d : ZMod p), d≠0 ∧ ∃ T : Finset (ZMod p), A+T=univ ∧
    (T+interval d k).card ≤ m ∧ R ≤ (ends (T+interval d k) d).card

theorem shorten {p : ℕ} [NeZero p] {k n b m R : ℕ} (np : 0 < n) (nk : n ≤ k)
    (cut : m ≤ b+R*(k-n)) {A : Finset (ZMod p)} (bad : crowded k m R A) :
    Green39AllIntervalThickenings.wins n b A := by
  obtain ⟨d,nz,T,full,sm,many⟩ := bad
  refine ⟨d,nz,T,full,?_⟩
  have gain := Green39NestedDilation.loss T d np (k-n)
  rw [Nat.add_sub_of_le nk] at gain
  have charge := Nat.mul_le_mul_right (k-n) many
  omega

theorem runs {c : ℝ} {R : ℕ} (margin : c-(R:ℝ)/2< -log 384) :
    Tendsto (fun p : Prime => (let _ : Fact p.val.Prime := ⟨p.property⟩
      chance (crowded (p:=p.val) (K p) (width 1 c p) R) (K p))) atTop (𝓝 0) := by
  obtain ⟨b,gap,low⟩ := exists_between margin
  let n := fun p : Prime => half (K p)
  have scale : ∀ᶠ p : Prime in atTop,0 < n p ∧ 1/2 ≤ Green39GapWindowScale.density 1 (K p)*((n p-1:ℕ):ℝ) := by
    filter_upwards [sample_top.eventually_ge_atTop (1:ℕ)] with p kp
    exact ⟨by dsimp [n,half];omega,cost (by omega)⟩
  apply squeeze_zero' (Eventually.of_forall (fun p => by unfold chance;positivity)) _ (lower_test low n scale)
  filter_upwards [Green39HalfLengthTest.budget gap] with p ⟨nk,cut⟩
  let _ : Fact p.val.Prime := ⟨p.property⟩
  have np : 0 < n p := by dsimp [n,half];omega
  unfold tested chance
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_le_card (show good (crowded (p:=p.val) (K p) (width 1 c p) R) (K p) ⊆
    good (Green39AllIntervalThickenings.wins (n p) (width 1 b p)) (K p) from
      fun A ha => mem_good.mpr ⟨(mem_good.mp ha).1,shorten np nk cut (mem_good.mp ha).2⟩)

/-- Given any witness, its full erosion also covers, with at most the same number of ends. -/
theorem canonical {p : ℕ} [NeZero p] (T A : Finset (ZMod p)) (d : ZMod p) {k : ℕ}
    (kp : 0 < k) (full : A+T=univ) :
    ∃ E : Finset (ZMod p), T⊆E ∧ A+E=univ ∧ E+interval d k=T+interval d k ∧
      (ends E d).card ≤ (ends (T+interval d k) d).card :=
  ⟨_,subset T d kp,Green39CanonicalErodedCover.covering T A d kp full,
    Green39CanonicalErodedCover.exact_expansion T d kp,ends_erosion T d kp⟩

#print axioms shorten
#print axioms runs
#print axioms canonical

end Green39IntervalExpansionStability
