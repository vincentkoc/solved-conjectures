import Green51AdaptiveRepairSeparation
import Green51FrobeniusCriticalScales

/-! # One adaptive cubic graph before the random cover window -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green51SparseOrbitCounts Green51LabelledOmissions
open Green51PowerOrbitOptima Green51RandomCubicWindow Green51SparseCoverTime Green51CubicStoppingTimes
open Green51BalancedOmissions
open scoped Classical Topology

namespace Green51AdaptiveShearRepair

theorem complete_of_shatters {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]
    {m n e : ℕ} {z : Fin n → K} {v : Fin n → Kˣ×K}
    (good : shatters m e z v) (a : Kˣ) : ∃ b : K,∀ c : K,afterOne z e v a b c=∅ := by
  classical
  obtain ⟨b,h⟩ := good a ∅ (empty_subset _)
  exact ⟨b,fun c => by simpa [liftCells] using h c⟩

variable {K : ℕ → Type*} [∀ i,Field (K i)] [∀ i,Fintype (K i)] [∀ i,CharP (K i) 2] [∀ i,Algebra F (K i)]

theorem sparse_repair_window (m e : ℕ → ℕ) (go : Tendsto m atTop atTop) (hm : ∀ i,2 ≤ m i)
    (dim : ∀ i,Fintype.card (K i)=2^m i)
    (thin : Tendsto (fun i => ((orbit (K i) (2^(e i+m i)-3)).card:ℝ)/Fintype.card (K i)) atTop (𝓝 0)) :
    ∃ n : ℕ → ℕ, (∀ i,n i≤2*m i) ∧
      (∀ i,let T := targetMass (orbitError (K i) (2^(e i+m i)-3))
           T/2≤loadAt (K i) (m i) (e i) (n i) ∧ loadAt (K i) (m i) (e i) (n i)≤T) ∧
      Tendsto (fun i => loadAt (K i) (m i) (e i) (n i)) atTop atTop ∧
      (∀ z : (i : ℕ) → (Fin (n i) → (K i)ˣ×K i) → Fin (n i) → K i,
        Tendsto (fun i => event_mean (fun v => ¬shatters (m i) (e i) (z i v) v)) atTop (𝓝 0)) ∧
      (∀ (z : (i : ℕ) → ℕ → K i) (extra : ℕ),
        Tendsto (fun i => prefixChance (z i) (e i) (n i+extra)) atTop (𝓝 0)) := by
  let ε := fun i => orbitError (K i) (2^(e i+m i)-3)
  have vanish : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε,orbitError,add_zero] using thin.add (sparse_index_limit m e go hm dim)
  have pos := fun i => (orbit_error_size (K:=K i) (2^(e i+m i)-3)).1
  choose n le lower upper using fun i => choose_rows (K:=K i) (dim i) (e i)
  have mass := (target_grows pos vanish).atTop_mul_const (by norm_num : (0:ℝ)<1/2)
  have grow : Tendsto (fun i => loadAt (K i) (m i) (e i) (n i)) atTop atTop := by
    refine tendsto_atTop_mono ?_ mass
    intro i
    simpa only [mul_one_div] using lower i
  refine ⟨n,le,fun i => ⟨lower i,upper i⟩,grow,?_,?_⟩
  · exact calibrated_failure m e n hm dim (sampling_cost m n go dim le) vanish upper
  · exact blind_failure m e n hm dim grow

end Green51AdaptiveShearRepair

#print axioms Green51AdaptiveShearRepair.complete_of_shatters
#print axioms Green51AdaptiveShearRepair.sparse_repair_window
