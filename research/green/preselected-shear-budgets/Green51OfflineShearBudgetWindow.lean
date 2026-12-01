import Green51OfflineCorrectionBounds

/-! # Deterministic generator budgets above and below the typical survivor count -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green51SparseOrbitCounts Green51PowerOrbitOptima
open Green51AdaptiveShearRepair Green51BalancedOmissions Green51SparseCoverTime Green51LabelledCoverPaths
open scoped Classical Topology

namespace Green51ShearLibraries

noncomputable def upperBudget (μ u : ℝ) : ℕ := ⌈μ+u⌉₊+⌈u⌉₊

theorem width_ratio {μ u a : ℝ} (non : 0≤μ) (pos : 0<u) (gap : μ+u≤a) :
    μ/(a-μ)^2 ≤ μ/u^2 := by
  have diff : u≤a-μ := by linarith
  exact div_le_div_of_nonneg_left non (sq_pos_of_pos pos) (by gcongr)

variable {K : ℕ → Type*} [∀ i,Field (K i)] [∀ i,Fintype (K i)] [∀ i,CharP (K i) 2] [∀ i,Algebra F (K i)]

theorem offline_budget_window (m e n : ℕ → ℕ) (hm : ∀ i,2 ≤ m i) (dim : ∀ i,Fintype.card (K i)=2^m i)
    (μ u : ℕ → ℝ) (load : ∀ i,loadAt (K i) (m i) (e i) (n i)=μ i) (up : ∀ i,0<u i)
    (grow : Tendsto u atTop atTop) (narrow : Tendsto (fun i => μ i/(u i)^2) atTop (𝓝 0))
    (correct : Tendsto (fun i => event_mean (fun v : Fin (n i) → (K i)ˣ×K i =>
      ¬shatters (m i) (e i) (fun _ => 0) v)) atTop (𝓝 0)) :
    (∃ B : (i : ℕ) → Fin (upperBudget (μ i) (u i)) → K i,
      ∀ z : (i : ℕ) → (Fin (n i) → (K i)ˣ×K i) → Fin (n i) → K i,
        Tendsto (fun i => event_mean (fun v => ¬physicalLibrary (library (B i)) (m i) (e i) (z i v) v)) atTop (𝓝 0)) ∧
    (∀ t : ℕ → ℕ,(∀ᶠ i in atTop,(t i:ℝ)+1+u i≤μ i) →
      ∀ (B : (i : ℕ) → Fin (t i) → K i) (z : (i : ℕ) → (Fin (n i) → (K i)ˣ×K i) → Fin (n i) → K i),
        Tendsto (fun i => event_mean (fun v => physicalLibrary (library (B i)) (m i) (e i) (z i v) v)) atTop (𝓝 0)) := by
  let a := fun i => ⌈μ i+u i⌉₊
  let b := fun i => ⌈u i⌉₊
  have bound (i : ℕ) : μ i+u i≤(a i:ℝ) := Nat.le_ceil _
  have pos (i : ℕ) : μ i < (a i:ℝ) := by linarith [bound i,up i]
  have non (i : ℕ) : 0≤μ i := (load i) ▸ load_nonneg (K:=K i) (m i) (e i) (n i)
  constructor
  · choose B good using fun i => offline_upper (hm i) (dim i) (e i) (a i) (b i) (fun _ _ => 0)
      (by rw [load];exact pos i)
    refine ⟨B,?_⟩
    intro z
    have bg : Tendsto b atTop atTop := tendsto_atTop.mpr (by
      intro k
      filter_upwards [grow.eventually_ge_atTop (k:ℝ)] with i h
      exact_mod_cast h.trans (Nat.le_ceil (u i)))
    have small := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).comp bg
    apply squeeze_zero (fun i => (event_unit _).1) _ (by simpa only [add_zero,Function.comp_def] using (correct.add narrow).add small)
    intro i
    have finite := good i
    rw [load i] at finite
    calc
      _ = event_mean (fun v => ¬physicalLibrary (library (B i)) (m i) (e i) (fun _ => 0) v) := by
        congr 1
        funext v
        exact propext (not_congr ((physical_iff (hm i) (dim i) (e i) (z i v) v (library (B i))).trans
          (physical_iff (hm i) (dim i) (e i) (fun _ => 0) v (library (B i))).symm))
      _ ≤ _ := finite.trans (add_le_add (add_le_add le_rfl (width_ratio (non i) (up i) (bound i))) le_rfl)
  · intro t cap B z
    apply squeeze_zero' (Eventually.of_forall (fun i => (event_unit _).1)) _ narrow
    filter_upwards [cap] with i h
    have gap : ((t i+1:ℕ):ℝ)<μ i := by push_cast;linarith [up i]
    have finite := offline_lower (hm i) (dim i) (e i) (z i) (B i) (by rw [load];exact gap)
    rw [load i] at finite
    apply finite.trans
    apply div_le_div_of_nonneg_left (non i) (sq_pos_of_pos (up i))
    push_cast
    have d : u i≤μ i-((t i:ℝ)+1) := by linarith
    exact sq_le_sq' (by linarith [up i]) d

end Green51ShearLibraries

#print axioms Green51ShearLibraries.upperBudget
#print axioms Green51ShearLibraries.width_ratio
#print axioms Green51ShearLibraries.offline_budget_window
