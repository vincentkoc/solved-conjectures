import Green51RandomErasureThreshold

/-! # Erasing a positive proportion of a preselected shear list in the original graph model -/

open scoped Pointwise

open Filter Green51FibreBalance Green51LabelledOmissions Green51ShearLibraries Green51SparseOrbitCounts
open Green51RandomCubicWindow Green51LabelledCoverPaths Green51BalancedOmissions
open scoped Classical Topology

namespace Green51ShearErasureCodes

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

noncomputable def survivorLabels {l : ℕ} (m e : ℕ) (v : Fin l → Kˣ×K) :=
  rowLabels (cells K (2^(e+m)-3)) (-(Algebra.trace F K 1+1)) v

noncomputable def erasureChance {l : ℕ} (m e n d : ℕ) (z : Fin l → K) (v : Fin l → Kˣ×K) : ℝ :=
  event_mean (fun B : Fin n → K => ∀ D : Finset (Fin n), D.card ≤ d →
    physicalLibrary (library (erase B D)) m e z v)

theorem field_threshold {E : ℕ → Type*} [∀ i, Field (E i)] [∀ i, Fintype (E i)]
    [∀ i, CharP (E i) 2] [∀ i, Algebra F (E i)] (m e l n d : ℕ → ℕ)
    (z : ∀ i, Fin (l i) → E i) (v : ∀ i, Fin (l i) → (E i)ˣ×E i) {R δ : ℝ}
    (field : ∀ᶠ i in atTop,2 ≤ m i ∧ Fintype.card (E i)=2^(m i))
    (ind : ∀ᶠ i in atTop,LinearIndependent F (fun j : survivorLabels (m i) (e i) (v i) => j.val.1))
    (pos : ∀ᶠ i in atTop,0 < (survivorLabels (m i) (e i) (v i)).card)
    (grow : Tendsto n atTop atTop)
    (interior : ∀ᶠ i in atTop,0<d i ∧ d i<n i ∧ d i≤n i/2)
    (rate : Tendsto (fun i => ((survivorLabels (m i) (e i) (v i)).card:ℝ)/n i) atTop (𝓝 R))
    (fraction : Tendsto (fun i => (d i:ℝ)/n i) atTop (𝓝 δ)) :
    (R < 1-Real.binEntropy δ/Real.log 2 →
      Tendsto (fun i => erasureChance (m i) (e i) (n i) (d i) (z i) (v i)) atTop (𝓝 1)) ∧
    (1-Real.binEntropy δ/Real.log 2 < R →
      Tendsto (fun i => erasureChance (m i) (e i) (n i) (d i) (z i) (v i)) atTop (𝓝 0)) := by
  let s := fun i => (survivorLabels (m i) (e i) (v i)).card
  have eq : ∀ᶠ i in atTop,success (s i) (n i) (d i)=erasureChance (m i) (e i) (n i) (d i) (z i) (v i) := by
    filter_upwards [field,ind] with i hi li
    exact (physical_probability hi.1 hi.2 (e i) (z i) (v i) (d i) li).symm
  obtain ⟨lo,hi⟩ := random_erasure_threshold s n d pos grow interior rate fraction
  exact ⟨fun r => (lo r).congr' eq,fun r => (hi r).congr' eq⟩

end Green51ShearErasureCodes

#print axioms Green51ShearErasureCodes.survivorLabels
#print axioms Green51ShearErasureCodes.erasureChance
#print axioms Green51ShearErasureCodes.field_threshold
