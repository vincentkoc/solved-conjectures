import Erdos478CanonicalMultiplicityDecoding

/-! Choose the observable resolution using just the modulus and its
sampling probability. Each fixed resolution becomes admissible eventually. -/
namespace Erdos478.MultiplicitySamples
open Filter Finset BinomialReadout ThinnedImages
open scoped Classical Topology

noncomputable def resolution (l : ℕ) : ℝ := 1/((l:ℝ)+1)

theorem resolution_pos (l : ℕ) : 0<resolution l := by unfold resolution;positivity

theorem resolution_zero : Tendsto resolution atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

noncomputable def settings (l : ℕ) : ℕ × ℝ × ℕ :=
  let h := enough_precision (resolution_pos l)
  ⟨h.choose,h.choose_spec.choose,h.choose_spec.choose_spec.choose⟩

theorem settings_spec (l : ℕ) : 0<(settings l).2.1 ∧ 0<(settings l).2.2 ∧
    ∀ m≥(settings l).2.2,errorBudget (settings l).1 (settings l).2.1 m<resolution l :=
  (enough_precision (resolution_pos l)).choose_spec.choose_spec.choose_spec

noncomputable def numberOfNodes (l : ℕ) := (requiredNodes (range ((settings l).1+1)) (depth (settings l).2.1)).card

def usable (s : ℕ → ℝ) (p l : ℕ) : Prop :=
  (settings l).2.2≤accuracy s p ∧ (numberOfNodes l:ℝ)*(2*Real.exp (-(frame p:ℝ)))≤resolution l

noncomputable def selected (s : ℕ → ℝ) (p : ℕ) := Nat.findGreatest (usable s p) p

theorem usable_eventually {L : Filter ℕ} (base : L≤atTop) (s : ℕ → ℝ)
    (bounds : ∀ᶠ p in L,0≤s p ∧ s p≤1/4) (signal : Tendsto (fun p ↦ s p*Real.log p) L atTop)
    (l : ℕ) : ∀ᶠ p in L,usable s p l := by
  have hi : ∀ᶠ p in L,0≤s p ∧ s p≤1/2 := bounds.mono fun p h ↦ ⟨h.1,by linarith [h.2]⟩
  filter_upwards [(accuracy_grows base hi signal).eventually_ge_atTop (settings l).2.2,
    ((histogram_risk_vanishes (numberOfNodes l)).eventually_lt_const (resolution_pos l)).filter_mono base] with p m er
  exact ⟨m,er.le⟩

theorem selected_grows {L : Filter ℕ} (base : L≤atTop) (s : ℕ → ℝ)
    (bounds : ∀ᶠ p in L,0≤s p ∧ s p≤1/4) (signal : Tendsto (fun p ↦ s p*Real.log p) L atTop) :
    Tendsto (selected s) L atTop := by
  apply tendsto_atTop.mpr
  intro l
  filter_upwards [(eventually_ge_atTop l).filter_mono base,usable_eventually base s bounds signal l] with p hp h
  exact Nat.le_findGreatest hp h

theorem selected_usable {L : Filter ℕ} (base : L≤atTop) (s : ℕ → ℝ)
    (bounds : ∀ᶠ p in L,0≤s p ∧ s p≤1/4) (signal : Tendsto (fun p ↦ s p*Real.log p) L atTop) :
    ∀ᶠ p in L,usable s p (selected s p) := by
  filter_upwards [usable_eventually base s bounds signal 0] with p h
  exact Nat.findGreatest_spec (Nat.zero_le p) h

end Erdos478.MultiplicitySamples

#print axioms Erdos478.MultiplicitySamples.resolution
#print axioms Erdos478.MultiplicitySamples.resolution_pos
#print axioms Erdos478.MultiplicitySamples.resolution_zero
#print axioms Erdos478.MultiplicitySamples.settings
#print axioms Erdos478.MultiplicitySamples.settings_spec
#print axioms Erdos478.MultiplicitySamples.numberOfNodes
#print axioms Erdos478.MultiplicitySamples.usable
#print axioms Erdos478.MultiplicitySamples.selected
#print axioms Erdos478.MultiplicitySamples.usable_eventually
#print axioms Erdos478.MultiplicitySamples.selected_grows
#print axioms Erdos478.MultiplicitySamples.selected_usable
