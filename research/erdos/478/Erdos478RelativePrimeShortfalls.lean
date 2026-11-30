import Erdos478ProgressionGateFields
import Erdos478PrefixDeficitBounds

/-! Conditional prime proportions with the counted primes as denominator.
Finite sets of exceptional observation primes disappear under any positive-density condition. -/
namespace Erdos478.SolvableConditioning
open Polynomial Finset Filter Topology BinaryGap FirstCollision FrobeniusCounts StoppedGaps
  ConditionalGaps RootMoments SplittingDensity GapDensity GapSieve GapVariance CollisionLaw
open scoped Classical
noncomputable section

def relative (X : ℕ) (G P : ℕ → Prop) : ℝ :=
  fraction X (fun p => G p ∧ P p)/fraction X G

theorem relative_counts (X : ℕ) (G P : ℕ → Prop) :
    relative X G P = (((Nat.primesLE X).filter (fun p => G p ∧ P p)).card : ℝ)/
      ((Nat.primesLE X).filter G).card := by
  classical
  unfold relative fraction
  by_cases zero : (Nat.primesLE X).card=0
  · have e := card_eq_zero.mp zero
    simp [e]
  · rw [div_div_div_cancel_right₀ (show ((Nat.primesLE X).card:ℝ)≠0 by exact_mod_cast zero)]
    congr! 6

theorem fraction_nonnegative (X : ℕ) (P : ℕ → Prop) : 0 ≤ fraction X P := by
  unfold fraction
  positivity

theorem fraction_mono_on (X : ℕ) {P Q : ℕ → Prop} (h : ∀ p,p.Prime → P p → Q p) :
    fraction X P ≤ fraction X Q := by
  unfold fraction
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card (show (Nat.primesLE X).filter P ⊆ (Nat.primesLE X).filter Q by
    intro p hp
    obtain ⟨pr,pp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨pr,h p (Nat.mem_primesLE.mp pr).2 pp⟩)

theorem relative_mono_on (X : ℕ) (G : ℕ → Prop) {P Q : ℕ → Prop}
    (h : ∀ p,p.Prime → G p → P p → Q p) : relative X G P≤relative X G Q :=
  div_le_div_of_nonneg_right
    (fraction_mono_on X (fun p pr ⟨gp,pp⟩ => ⟨gp,h p pr gp pp⟩)) (fraction_nonnegative X G)

theorem finite_change_fraction (pit : DegreeOnePrimeIdealTheorem) (P Q : ℕ → Prop) (N : ℕ)
    (same : ∀ p,N<p → p.Prime → (P p ↔ Q p)) :
    Tendsto (fun X => fraction X P-fraction X Q) atTop (𝓝 0) := by
  let A := countingAverage pit
  let mark (R : ℕ → Prop) (p : ℕ) : ℝ := if R p then 1 else 0
  have h := A.finite_change (a:=mark P) (b:=mark Q) N (fun p hp pr => by simp only [mark,same p hp pr])
  apply h.congr
  intro X
  exact congrArg₂ (·-·) (ordinary_eq X P) (ordinary_eq X Q)

theorem relative_finite_upper (pit : DegreeOnePrimeIdealTheorem) (G P Q : ℕ → Prop)
    {d c : ℝ} (pos : 0<d) (density : Tendsto (fun X => fraction X G) atTop (𝓝 d))
    (N : ℕ) (imp : ∀ p,N<p → p.Prime → G p → P p → Q p)
    (freq : ∀ ε : ℝ,0<ε → ∀ᶠ X : ℕ in atTop,relative X G Q<c+ε) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ X : ℕ in atTop, relative X G P<c+ε := by
  let V (p : ℕ) := N<p ∧ P p
  have eq := finite_change_fraction pit (fun p => G p ∧ P p) (fun p => G p ∧ V p) N
    (fun p hp _ => by simp [V,hp])
  have diff : Tendsto (fun X => relative X G P-relative X G V) atTop (𝓝 0) := by
    have h := eq.div density pos.ne'
    rw [zero_div] at h
    apply h.congr
    intro X
    exact sub_div ..
  filter_upwards [diff.eventually_lt_const (half_pos he), freq (ε/2) (half_pos he)] with X h₁ h₂
  have h₃ := relative_mono_on X G (P:=V) (Q:=Q) (fun p pr gp ⟨np,pp⟩ => imp p np pr gp pp)
  linarith

theorem relative_complement (X : ℕ) (G P : ℕ → Prop) (pos : 0<fraction X G) :
    relative X G (fun p => ¬P p)=1-relative X G P := by
  have diff : fraction X (fun p => G p ∧ ¬P p) =
      fraction X G-fraction X (fun p => G p ∧ P p) := by
    rw [← ordinary_eq X (fun p => G p ∧ ¬P p),← ordinary_eq X G,← ordinary_eq X (fun p => G p ∧ P p),← map_sub]
    congr 1
    funext p
    by_cases hg : G p <;> by_cases hp : P p <;> simp [hg,hp]
  unfold relative
  rw [diff,sub_div,div_self pos.ne']

#print axioms relative_counts
#print axioms relative_mono_on
#print axioms finite_change_fraction
#print axioms relative_finite_upper
#print axioms relative_complement
end
end Erdos478.SolvableConditioning
