import Green39GrowingPrimeProfile

/-! # The exact Green 39 prime event restricted to the typical expansion profile -/

open Finset Real Filter Topology Green39PrimeAffineThreshold Green39IndependentSliceProbability
open Green39GrowingPrimeProfile Green39TypicalDifferenceSet Green39SharpAffineHoles
open scoped Classical Pointwise

namespace Green39PrimeProfileSource

noncomputable def constrained (r₀ : ℕ→ℕ) (ε : ℝ) (p : Prime) : ℝ :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  let k := p.val.sqrt
  chance (fun A : Finset (ZMod p.val) =>
    (∃ T : Finset (ZMod p.val),T.card ≤ 100*k ∧ A+T=univ) ∧
      ∀ r≥r₀ k,¬far ε k r A) k

theorem finite_gap (r₀ : ℕ→ℕ) (ε : ℝ) (p : Prime) :
    0 ≤ (Green39.proportionCoverable p.val p.val.sqrt (100*p.val.sqrt):ℝ)-constrained r₀ ε p ∧
    (Green39.proportionCoverable p.val p.val.sqrt (100*p.val.sqrt):ℝ)-constrained r₀ ε p ≤ deviation r₀ ε p := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  let k := p.val.sqrt
  rw [source_proportion (Nat.sqrt_le_self _)]
  let P := fun A : Finset (ZMod p.val) => ∃ T : Finset (ZMod p.val),T.card≤100*k ∧ A+T=univ
  let B := fun A : Finset (ZMod p.val) => ∃ r≥r₀ k,far ε k r A
  let Q := fun A => P A ∧ ∀ r≥r₀ k,¬far ε k r A
  change 0≤chance P k-chance Q k ∧ chance P k-chance Q k ≤ chance B k
  refine ⟨sub_nonneg.mpr (chance_mono k (fun _ h => h.1)),?_⟩
  have sub : chance P k ≤ chance (fun A => Q A ∨ B A) k := chance_mono k (by
    intro A h
    by_cases bad : B A
    · exact Or.inr bad
    · exact Or.inl ⟨h,fun r hr far' => bad ⟨r,hr,far'⟩⟩)
  linarith only [sub.trans (chance_or k Q B)]

theorem gap_limit (r₀ : ℕ→ℕ) (grow : Tendsto r₀ atTop atTop) {ε : ℝ} (ep : 0<ε) :
    Tendsto (fun p : Prime => (Green39.proportionCoverable p.val p.val.sqrt (100*p.val.sqrt):ℝ)
      -constrained r₀ ε p) atTop (𝓝 0) :=
  squeeze_zero (fun p => (finite_gap r₀ ε p).1) (fun p => (finite_gap r₀ ε p).2) (uniform_limit r₀ grow ep)

theorem green39_iff (r₀ : ℕ→ℕ) (grow : Tendsto r₀ atTop atTop) {ε : ℝ} (ep : 0<ε) :
    Tendsto (fun p : Prime => (Green39.proportionCoverable p.val p.val.sqrt (100*p.val.sqrt):ℝ))
      atTop (𝓝 1) ↔ Tendsto (constrained r₀ ε) atTop (𝓝 1) := by
  have delta := gap_limit r₀ grow ep
  constructor
  · intro h
    simpa only [sub_zero,Pi.sub_apply,sub_sub_cancel] using h.sub delta
  · intro h
    simpa only [zero_add,Pi.add_apply,sub_add_cancel] using delta.add h

#print axioms finite_gap
#print axioms gap_limit
#print axioms green39_iff

end Green39PrimeProfileSource
