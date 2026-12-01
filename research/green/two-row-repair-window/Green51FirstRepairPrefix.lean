import Green51HereditaryShearCorrection
import Green51FiniteCorrectionTails
import Green51SparseAdaptiveRepairWindow

/-! # Finite stopping index for the first prefix admitting every one-graph correction -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green51SparseOrbitCounts Green51AdaptiveShearRepair
open Green51BalancedOmissions Green51CubicStoppingTimes Green51LabelledCoverPaths
open scoped Classical Topology

namespace Green51RepairCapacity

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

noncomputable def repairPrefix {N : ℕ} (m e : ℕ) (v : Fin N → Kˣ×K) (k : ℕ) : Prop :=
  ∃ h : k≤N, shatters m e (fun _ => 0) (fun i => v (Fin.castLE h i))

noncomputable def firstRepair {N : ℕ} (m e : ℕ) (v : Fin N → Kˣ×K) : ℕ :=
  firstBy (N+1) (repairPrefix m e v)

theorem prefix_upright {m k l N : ℕ} (hm : 2 ≤ m) (dim : Fintype.card K=2^m)
    (e : ℕ) (v : Fin N → Kˣ×K) (step : k≤l) (cap : l≤N)
    (good : repairPrefix m e v k) : repairPrefix m e v l := by
  obtain ⟨h,success⟩ := good
  refine ⟨cap,?_⟩
  exact shatters_extension hm dim e (Fin.castLE step) (fun i => v (Fin.castLE cap i))
    (fun _ => 0) (fun _ => 0) success

theorem first_two_values {m N : ℕ} (hm : 2 ≤ m) (dim : Fintype.card K=2^m)
    (e : ℕ) (v : Fin N → Kˣ×K) (n2 : 2 ≤ N) (low : ¬repairPrefix m e v (N-2))
    (high : repairPrefix m e v N) : firstRepair m e v=N-1 ∨ firstRepair m e v=N := by
  let ok := repairPrefix m e v
  let exists_ : ∃ j,j=N+1 ∨ ok j := ⟨N+1,Or.inl rfl⟩
  let k := Nat.find exists_
  have small : k≤N := Nat.find_min' exists_ (Or.inr high)
  have accepted : ok k := (Nat.find_spec exists_).resolve_left (by omega)
  have after : N-2<k := by
    by_contra! early
    exact low (prefix_upright hm dim e v early (Nat.sub_le _ _) accepted)
  change k=N-1 ∨ k=N
  omega

theorem prefix_probability {A : Type*} [Fintype A] [Nonempty A] {k N : ℕ} (le : k≤N)
    (P : (Fin k → A) → Prop) : event_mean (fun v : Fin N → A => P (fun i => v (Fin.castLE le i)))=event_mean P := by
  classical
  rw [event_card,event_card,count_filter,count_filter]
  have same := prefix_rate le (univ.filter P)
  simpa only [mem_filter,mem_univ,true_and] using same

theorem first_pair_error {m N : ℕ} (hm : 2 ≤ m) (dim : Fintype.card K=2^m)
    (e : ℕ) (n2 : 2 ≤ N) :
    event_mean (fun v : Fin N → Kˣ×K => firstRepair m e v≠N-1 ∧ firstRepair m e v≠N) ≤
    event_mean (fun v : Fin (N-2) → Kˣ×K => shatters m e (fun _ => 0) v) +
      event_mean (fun v : Fin N → Kˣ×K => ¬shatters m e (fun _ => 0) v) := by
  let le : N-2≤N := Nat.sub_le _ _
  rw [←prefix_probability le (fun v => shatters m e (fun _ => 0) v)]
  apply union_upper
  intro v outside
  by_contra! neg
  have low : ¬repairPrefix m e v (N-2) := fun ⟨_,h⟩ => neg.1 h
  have high : repairPrefix m e v N := ⟨le_refl _,neg.2⟩
  exact (first_two_values hm dim e v n2 low high).elim outside.1 outside.2

end Green51RepairCapacity

#print axioms Green51RepairCapacity.repairPrefix
#print axioms Green51RepairCapacity.firstRepair
#print axioms Green51RepairCapacity.prefix_upright
#print axioms Green51RepairCapacity.first_two_values
#print axioms Green51RepairCapacity.prefix_probability
#print axioms Green51RepairCapacity.first_pair_error
