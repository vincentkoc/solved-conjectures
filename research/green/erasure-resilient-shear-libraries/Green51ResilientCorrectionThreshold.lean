import Green51ShearDistanceProbability

/-! # The threshold in the mean number of bad messages -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green51LabelledOmissions Green51ShearLibraries Green51SparseOrbitCounts
open Green51RandomCubicWindow Green51LabelledCoverPaths Green51BalancedOmissions
open scoped Classical Topology

namespace Green51ShearErasureCodes

noncomputable def success (s t d : ℕ) : ℝ :=
  event_mean (fun M : Fin t → Fin s → F => codeDistanceAbove M d)

theorem success_bounds (s t d : ℕ) (pos : 0<s) :
    1-meanLow s t d ≤ success s t d ∧ success s t d ≤ 1/(1+meanLow s t d) := by
  have ⟨a,b⟩ := distance_bounds s t d pos
  have prob : success s t d ≤ 1 := (event_unit _).2
  have non : 0 ≤ mass t d := (event_unit _).1
  have μ : 0 ≤ meanLow s t d := mul_nonneg (Nat.cast_nonneg _) non
  refine ⟨a,(le_div_iff₀ (by linarith)).2 ?_⟩
  change success s t d*(meanLow s t d+1-mass t d) ≤ 1-mass t d at b
  nlinarith only [b,mul_nonneg (sub_nonneg.mpr prob) non]

theorem mass_threshold (s t d : ℕ → ℕ) (pos : ∀ᶠ i in atTop,0<s i) :
    (Tendsto (fun i => meanLow (s i) (t i) (d i)) atTop (𝓝 0) →
      Tendsto (fun i => success (s i) (t i) (d i)) atTop (𝓝 1)) ∧
    (Tendsto (fun i => meanLow (s i) (t i) (d i)) atTop atTop →
      Tendsto (fun i => success (s i) (t i) (d i)) atTop (𝓝 0)) := by
  constructor
  · intro small
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun i => 1-meanLow (s i) (t i) (d i)) (h:=fun _ => 1)
    · simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub small
    · exact tendsto_const_nhds
    · filter_upwards [pos] with i h
      exact (success_bounds _ _ _ h).1
    · exact Eventually.of_forall fun i => (event_unit _).2
  · intro large
    have big : Tendsto (fun i => 1+meanLow (s i) (t i) (d i)) atTop atTop :=
      tendsto_atTop_mono (fun i => by linarith) large
    have bot : ∀ᶠ i in atTop, 0 ≤ success (s i) (t i) (d i) :=
      Eventually.of_forall fun i => (event_unit _).1
    have top : ∀ᶠ i in atTop, success (s i) (t i) (d i) ≤ (1+meanLow (s i) (t i) (d i))⁻¹ := by
      filter_upwards [pos] with i h
      simpa only [one_div] using (success_bounds (s i) (t i) (d i) h).2
    exact squeeze_zero' bot top big.inv_tendsto_atTop

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

theorem physical_probability {m n t : ℕ} (hm : 2 ≤ m) (dim : Fintype.card K=2^m) (e : ℕ)
    (z : Fin n → K) (v : Fin n → Kˣ×K) (d : ℕ) :
    let S := rowLabels (cells K (2^(e+m)-3)) (-(Algebra.trace F K 1+1)) v
    LinearIndependent F (fun j : S => j.val.1) →
      event_mean (fun B : Fin t → K => ∀ D : Finset (Fin t),D.card ≤ d → physicalLibrary (library (erase B D)) m e z v)=
        success S.card t d := physical_erasure_law hm dim e z v d

end Green51ShearErasureCodes

#print axioms Green51ShearErasureCodes.success
#print axioms Green51ShearErasureCodes.success_bounds
#print axioms Green51ShearErasureCodes.mass_threshold
#print axioms Green51ShearErasureCodes.physical_probability
