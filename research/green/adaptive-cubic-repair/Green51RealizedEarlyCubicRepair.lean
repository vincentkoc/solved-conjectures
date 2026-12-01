import Green51SparseAdaptiveRepairWindow
import Green51RealizedSparseCoverWindows

/-! # An explicit finite-field sequence with a diverging adaptive advantage -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green51SparseOrbitCounts Green51PowerOrbitOptima
open Green51RandomCubicWindow Green51SparseCoverTime Green51CubicStoppingTimes Green51BalancedOmissions
open scoped Classical Topology

namespace Green51AdaptiveShearRepair

theorem load_antitone (K : Type*) [Field K] [Fintype K] (m e : ℕ) :
    Antitone (loadAt K m e) := by
  intro r s order
  unfold loadAt rate
  gcongr <;> norm_num

theorem realized_repair_gap :
    let E := fun i => GaloisField 2 (extensionDegree i)
    letI : (i : ℕ) → Fintype (E i) := fun _ => Fintype.ofFinite _
    ∃ n : ℕ → ℕ,
      (∀ L : ℕ,∀ᶠ i in atTop,n i+L<criticalRows i 0) ∧
      (∀ z : (i : ℕ) → (Fin (n i) → (E i)ˣ×E i) → Fin (n i) → E i,
        Tendsto (fun i => event_mean (fun v => ¬shatters (extensionDegree i) (i+3) (z i v) v)) atTop (𝓝 0)) ∧
      (∀ (z : (i : ℕ) → ℕ → E i) (extra : ℕ),
        Tendsto (fun i => prefixChance (z i) (i+3) (n i+extra)) atTop (𝓝 0)) := by
  let E := fun i => GaloisField 2 (extensionDegree i)
  letI : (i : ℕ) → Fintype (E i) := fun _ => Fintype.ofFinite _
  have dim (i : ℕ) : Fintype.card (E i)=2^extensionDegree i := by
    rw [←Nat.card_eq_fintype_card]
    exact GaloisField.card 2 _ (by have := degree_lower i;omega)
  have ge : Tendsto (fun i : ℕ => i+3) atTop atTop :=
    tendsto_atTop_mono (fun i => (show i ≤ i+3 by omega)) tendsto_id
  have scale := realized_parameters 0 dim
  have crit : Tendsto (fun i => loadAt (E i) (extensionDegree i) (i+3) (criticalRows i 0)) atTop (𝓝 1) := by
    simpa only [loadAt,rate,mul_one_div,pow_zero,div_one] using scale.2
  obtain ⟨n,_,_,grow,adaptive,blind⟩ := sparse_repair_window extensionDegree (fun i => i+3)
    (tendsto_atTop_mono degree_lower ge) (fun i => by have := degree_lower i;omega) dim scale.1
  refine ⟨n,?_,adaptive,blind⟩
  intro L
  have enlarged := grow.atTop_mul_const (show 0<rate L by unfold rate;positivity)
  filter_upwards [crit.eventually_lt_const (by norm_num : (1:ℝ)<2),enlarged.eventually_ge_atTop 2] with i small big
  by_contra! order
  have cmp := load_antitone (E i) (extensionDegree i) (i+3) order
  have eq : loadAt (E i) (extensionDegree i) (i+3) (n i+L)=loadAt (E i) (extensionDegree i) (i+3) (n i)*rate L := by
    simp [loadAt,rate,pow_add]
    ring
  rw [eq] at cmp
  linarith

end Green51AdaptiveShearRepair

#print axioms Green51AdaptiveShearRepair.load_antitone
#print axioms Green51AdaptiveShearRepair.realized_repair_gap
