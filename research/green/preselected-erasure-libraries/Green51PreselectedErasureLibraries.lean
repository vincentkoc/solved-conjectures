import Green51OfflineErasureWindow

/-! # Field sequences attaining the unit-rate erasure window -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green51SparseOrbitCounts Green51PowerOrbitOptima
open Green51AdaptiveShearRepair Green51BalancedOmissions Green51SparseCoverTime Green51LabelledCoverPaths
open Green51CubicStoppingTimes Green51SparseOrbitCounts
open scoped Classical Topology

open Green51ShearLibraries

namespace Green51ShearLibraryInsurance

theorem realized_erasure_window :
    let E := fun i => GaloisField 2 (extensionDegree i)
    letI : (i : ℕ) → Fintype (E i) := fun _ => Fintype.ofFinite _
    ∃ n : ℕ → ℕ,(∀ i,n i ≤ 2*extensionDegree i) ∧
      let μ := fun i => loadAt (E i) (extensionDegree i) (i+3) (n i)
      Tendsto μ atTop atTop ∧
      (∀ d : ℕ → ℕ,Tendsto (fun i => (d i:ℝ)/μ i) atTop (𝓝 0) →
        ∃ (t : ℕ → ℕ) (B : (i : ℕ) → Fin (t i) → E i),Tendsto (fun i => (t i:ℝ)/μ i) atTop (𝓝 1) ∧
          ∀ z : (i : ℕ) → (Fin (n i) → (E i)ˣ×E i) → Fin (n i) → E i,
            Tendsto (fun i => event_mean (fun v => ¬robust (B i) (d i) (extensionDegree i) (i+3) (z i v) v)) atTop (𝓝 0)) ∧
      (∀ (δ : ℝ),0<δ → ∀ (t d : ℕ → ℕ),(∀ᶠ i in atTop,((t i-d i:ℕ):ℝ) ≤ (1-δ)*μ i) →
        ∀ (B : (i : ℕ) → Fin (t i) → E i) (z : (i : ℕ) → (Fin (n i) → (E i)ˣ×E i) → Fin (n i) → E i),
          Tendsto (fun i => event_mean (fun v => robust (B i) (d i) (extensionDegree i) (i+3) (z i v) v)) atTop (𝓝 0)) ∧
      (∀ (z : (i : ℕ) → ℕ → E i) (extra : ℕ),
        Tendsto (fun i => prefixChance (z i) (i+3) (n i+extra)) atTop (𝓝 0)) := by
  let E := fun i => GaloisField 2 (extensionDegree i)
  letI : (i : ℕ) → Fintype (E i) := fun _ => Fintype.ofFinite _
  have dim (i : ℕ) : Fintype.card (E i)=2^extensionDegree i := by
    rw [←Nat.card_eq_fintype_card]
    exact GaloisField.card 2 _ (by have := degree_lower i;omega)
  have up : Tendsto (fun i : ℕ => i+3) atTop atTop :=
    tendsto_atTop_mono (fun i => (show i ≤ i+3 by omega)) tendsto_id
  exact offline_erasure_window extensionDegree (fun i => i+3) (tendsto_atTop_mono degree_lower up)
    (fun i => by have := degree_lower i;omega) dim (realized_parameters 0 dim).1

end Green51ShearLibraryInsurance

#print axioms Green51ShearLibraryInsurance.realized_erasure_window
