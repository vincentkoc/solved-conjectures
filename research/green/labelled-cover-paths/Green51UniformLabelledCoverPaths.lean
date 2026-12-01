import Green51ConditionalCoverHistories
import Green51CriticalProjectedIndependence

/-! # Joint sparse cover histories for arbitrary future horizons -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green51BalancedOmissions Green51LabelledOmissions
open Green51RandomCubicWindow Green51PowerOrbitOptima
open scoped Topology Classical

namespace Green51LabelledCoverPaths

variable {K : ℕ → Type*} [∀ i,Field (K i)] [∀ i,Fintype (K i)]
    [∀ i,CharP (K i) 2] [∀ i,Algebra F (K i)]

theorem uniform_graph_paths (m e n : ℕ → ℕ) (go : Tendsto m atTop atTop) (hm : ∀ i,2 ≤ m i)
    (dim : ∀ i,Fintype.card (K i)=2^m i)
    (thin : Tendsto (fun i => ((orbit (K i) (2^(e i+m i)-3)).card:ℝ)/Fintype.card (K i))
      atTop (𝓝 0)) {lam : ℝ} (positive : 0 < lam)
    (scale : Tendsto (fun i => (Fintype.card (K i):ℝ)*(orbit (K i) (2^(e i+m i)-3)).card/
      (2:ℝ)^(n i)) atTop (𝓝 lam)) :
    ∃ δ : ℕ → ℝ,Tendsto δ atTop (𝓝 0) ∧ ∀ i L
      (z : (Fin (n i) → (K i)ˣ×K i) → Fin (n i) → K i)
      (a : (Fin (n i) → (K i)ˣ×K i) → Fin L → (K i)ˣ)
      (c : (Fin (n i) → (K i)ˣ×K i) → (Fin L → K i) → Fin L → K i)
      (P : (Fin (L+1) → Finset (K i×K i)) → Prop),
      let d := 2^(e i+m i)-3
      let w := -(Algebra.trace F (K i) 1+1)
      |event_mean (fun p : (Fin (n i) → (K i)ˣ×K i)×(Fin L → K i) =>
        P (physicalHistory (e i) (z p.1) p.1 (a p.1) p.2 (c p.1 p.2)))-
        finite_mean (fun u => idealChance d (coinSet (cells (K i) d) (n i) u) w P)| ≤ δ i := by
  let w := fun i => -(Algebra.trace F (K i) 1+1)
  have rank := graph_horizontal_rank m e n w go hm dim thin positive scale
  have initial := sparse_label_variation m e n w go hm dim thin positive scale
  have sum := rank.add initial
  rw [zero_add] at sum
  exact ⟨_,sum,fun i _ z a c P => physical_history_error (hm i) (dim i) (e i) z a c P⟩

end Green51LabelledCoverPaths

#print axioms Green51LabelledCoverPaths.uniform_graph_paths
