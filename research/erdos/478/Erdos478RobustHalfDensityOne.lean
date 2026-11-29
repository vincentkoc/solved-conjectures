import Erdos478EvenGapHalfDomination
import Erdos478HalfCreditAverage

/-! Relative density one for fixed deficits surviving every allowed erasure in both open halves. -/
namespace Erdos478.HalfDeficitDensity
open Finset Filter Topology PrimeSpacing GapDensity EvenGapBlocks
open scoped Classical
noncomputable section

theorem worst_density_one (pit : DegreeOnePrimeIdealTheorem) (b D : ℕ) {c : ℝ} (hc : 3<c) :
    Tendsto (fun X => primeFraction X (fun p => D≤worstDeficit c b p)) atTop (𝓝 1) := by
  let A := countingAverage pit
  let a := (3+c)/2
  have ha : 3<a := by dsimp [a];linarith
  have ac : a<c := by dsimp [a];linarith
  let P := fun p => D≤worstDeficit c b p
  let Q := fun p => Separated a p ∧ ¬P p
  have rare := rare_of_bounded_samples A Q (2*((D+b:ℕ):ℝ)) (by
    intro n
    filter_upwards [sampled_worst n b ac] with p bound pr h
    obtain ⟨sep,low⟩ := h
    have lt : worstDeficit c b p<D := lt_of_not_ge low
    exact (bound pr sep).trans (by exact_mod_cast Nat.mul_le_mul_left 2 (Nat.add_le_add_right lt.le b)))
  have off : Tendsto (fun X => primeFraction X (fun p => ¬Separated a p)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x:=(1:ℝ))).sub (all_pairs_density_one ha)
    rw [sub_self] at h
    exact h.congr' ((fraction_complement (Separated a)).mono fun _ eq => eq.symm)
  have zero : Tendsto (fun X => primeFraction X (fun p => ¬P p)) atTop (𝓝 0) := by
    have small : Tendsto (fun X => ordinary X (primeEvent Q)) atTop (𝓝 0) := rare
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun X => ordinary X (primeEvent Q)+primeFraction X (fun p => ¬Separated a p))
        atTop (𝓝 0) by simpa only [add_zero] using small.add off)
    · exact Eventually.of_forall (fun X => by unfold primeFraction;positivity)
    · apply Eventually.of_forall
      intro X
      rw [←ordinary_event,←ordinary_event,←map_add]
      apply A.mono
      intro p _
      by_cases hp : P p <;> by_cases hs : Separated a p <;> simp [primeEvent,Q,hp,hs]
  have one := (tendsto_const_nhds (x:=(1:ℝ))).sub zero
  rw [sub_zero] at one
  exact one.congr' ((fraction_complement P).mono fun _ eq => by dsimp only;linarith)

theorem measured_half_deficit_iff (b D p : ℕ) (c : ℝ) :
    D≤worstDeficit c b p ↔
      ∀ J ∈ ({Ico 1 (p/2), Ioo (p/2) p} : Finset (Finset ℕ)),
        ∀ W : Finset (Finset ℕ), W.card ≤ b →
          (∀ w ∈ W, ∀ x ∈ w, ∀ y ∈ w, x ≤ y + ⌊(p:ℝ)/(Real.log p)^c⌋₊) →
          let S := J \ W.biUnion id
          (S.image (fun i => i.factorial % p)).card + D ≤ S.card := by
  rw [le_worst_iff]
  constructor
  · intro h J half W card width
    have v := h J W ⟨half,card,width⟩
    have le := card_image_le (s:=J \ W.biUnion id) (f:=fun i => i.factorial % p)
    unfold indexDeficit at v
    omega
  · intro h J W valid
    have v := h J valid.1 W valid.2.1 valid.2.2
    unfold indexDeficit
    omega

#print axioms worst_density_one
#print axioms measured_half_deficit_iff
end
end Erdos478.HalfDeficitDensity
