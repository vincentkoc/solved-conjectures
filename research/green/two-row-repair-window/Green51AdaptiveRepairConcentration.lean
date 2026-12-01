import Green51FirstRepairPrefix
import Green51TwoRowRepairWindow
import Green51RealizedSparseCoverWindows

/-! # Two-point concentration of the first prefix admitting all cubic graph corrections -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green51SparseOrbitCounts Green51PowerOrbitOptima
open Green51RandomCubicWindow Green51AdaptiveShearRepair Green51SparseCoverTime Green51BalancedOmissions
open Green51LabelledCoverPaths Green51CubicStoppingTimes
open scoped Classical Topology

namespace Green51RepairCapacity

variable {K : ℕ → Type*} [∀ i,Field (K i)] [∀ i,Fintype (K i)] [∀ i,CharP (K i) 2] [∀ i,Algebra F (K i)]

theorem first_repair_concentration (m e : ℕ → ℕ) (go : Tendsto m atTop atTop) (hm : ∀ i,2 ≤ m i)
    (dim : ∀ i,Fintype.card (K i)=2^m i)
    (thin : Tendsto (fun i => ((orbit (K i) (2^(e i+m i)-3)).card:ℝ)/Fintype.card (K i)) atTop (𝓝 0)) :
    ∃ n : ℕ → ℕ, (∀ i,m i ≤ n i ∧ n i≤2*m i) ∧
      (∀ i,let T := tunedMass (orbitError (K i) (2^(e i+m i)-3))
        T/2≤loadAt (K i) (m i) (e i) (n i) ∧ loadAt (K i) (m i) (e i) (n i)≤T) ∧
      Tendsto (fun i => event_mean (fun u : Fin (n i) → (K i)ˣ×K i =>
        firstRepair (m i) (e i) u≠n i-1 ∧ firstRepair (m i) (e i) u≠n i)) atTop (𝓝 0) ∧
      (∀ (z : (i : ℕ) → ℕ → K i) (extra : ℕ),
        Tendsto (fun i => prefixChance (z i) (e i) (n i+extra)) atTop (𝓝 0)) := by
  obtain ⟨n,rows,load,early,late,blind⟩ := sparse_two_row_window m e go hm dim thin
  refine ⟨n,rows,load,?_,blind⟩
  have pair := (early (fun _ _ _ => 0)).add (late (fun _ _ _ => 0))
  apply squeeze_zero (fun _ => (event_unit _).1) _ (by simpa only [add_zero] using pair)
  intro i
  exact first_pair_error (hm i) (dim i) (e i) ((hm i).trans (rows i).1)

theorem realized_two_rows :
    let E := fun i => GaloisField 2 (extensionDegree i)
    letI : (i : ℕ) → Fintype (E i) := fun _ => Fintype.ofFinite _
    ∃ n : ℕ → ℕ,
      Tendsto (fun i => event_mean (fun u : Fin (n i) → (E i)ˣ×E i =>
        firstRepair (extensionDegree i) (i+3) u≠n i-1 ∧ firstRepair (extensionDegree i) (i+3) u≠n i)) atTop (𝓝 0) ∧
      (∀ (z : (i : ℕ) → ℕ → E i) (extra : ℕ),
        Tendsto (fun i => prefixChance (z i) (i+3) (n i+extra)) atTop (𝓝 0)) := by
  let E := fun i => GaloisField 2 (extensionDegree i)
  letI : (i : ℕ) → Fintype (E i) := fun _ => Fintype.ofFinite _
  have dim (i : ℕ) : Fintype.card (E i)=2^extensionDegree i := by
    rw [←Nat.card_eq_fintype_card]
    exact GaloisField.card 2 _ (by have := degree_lower i;omega)
  have up : Tendsto (fun i : ℕ => i+3) atTop atTop :=
    tendsto_atTop_mono (fun i => (show i ≤ i+3 by omega)) tendsto_id
  obtain ⟨n,_,_,hit,blind⟩ := first_repair_concentration extensionDegree (fun i => i+3)
    (tendsto_atTop_mono degree_lower up) (fun i => by have := degree_lower i;omega) dim (realized_parameters 0 dim).1
  exact ⟨n,hit,blind⟩

end Green51RepairCapacity

#print axioms Green51RepairCapacity.first_repair_concentration
#print axioms Green51RepairCapacity.realized_two_rows
