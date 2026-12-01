import Green51UnitTraceSampleTransfer
import Green51FrobeniusOrbitPairBudget

/-! # Point probabilities among the original punctured trace rows -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green51BalancedOmissions Green51PowerOrbitOptima
open Green51RandomFrobeniusShears Green51RandomCubicWindow Green51EvenRelationCovers
open scoped Classical Topology

namespace Green51SparseOrbitCounts

variable {K : ℕ → Type*} [∀ i,Field (K i)] [∀ i,Fintype (K i)]
    [∀ i,CharP (K i) 2] [∀ i,Algebra F (K i)]

theorem unit_point_law (j n : ℕ → ℕ) (w : ℕ → F) (lam : ℝ) (pj : ∀ i,0 < j i)
    (scale : Tendsto (fun i => ((cells (K i) (j i)).card:ℝ)*rate (n i)) atTop (𝓝 lam))
    (rare : Tendsto (fun i => rate (n i)) atTop (𝓝 0))
    (thin : Tendsto (fun i => orbitError (K i) (j i)) atTop (𝓝 0))
    (puncture : Tendsto (fun i => (n i:ℝ)/Fintype.card (K i)) atTop (𝓝 0)) (b : ℕ) :
    Tendsto (fun i => event_mean (fun v : Fin (n i) → (K i)ˣ×K i =>
      survivors (cells (K i) (j i)) (fun p => event (Fin (n i)) p (w i)) v=b))
      atTop (𝓝 (lam^b/b.factorial*Real.exp (-lam))) := by
  let D := fun i => cells (K i) (j i)
  let P := fun i (u : Fin (n i) → K i×K i) => (omitted (D i) (w i) u).card=b
  have full : Tendsto (fun i => event_mean (P i)) atTop (𝓝 (lam^b/b.factorial*Real.exp (-lam))) :=
    full_point_law D w n (fun i => orbitError (K i) (j i)) lam (fun i => no_zero_cell _)
      (fun i => by unfold orbitError; positivity) (fun i => orbit_cell_budget (pj i)) scale rare thin b
  have h (i : ℕ) := puncture_error (n i) (P i)
  simp only [P,punctured_omission] at h
  have low : Tendsto (fun i => event_mean (P i)-(n i:ℝ)/Fintype.card (K i)) atTop
      (𝓝 (lam^b/b.factorial*Real.exp (-lam))) := by simpa only [sub_zero] using full.sub puncture
  have high : Tendsto (fun i => event_mean (P i)+(n i:ℝ)/Fintype.card (K i)) atTop
      (𝓝 (lam^b/b.factorial*Real.exp (-lam))) := by simpa only [add_zero] using full.add puncture
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le low high
  · intro i
    change event_mean (P i) - _ ≤ _
    have bound := (abs_le.mp (h i)).1
    dsimp only [P,D] at *
    linarith
  · intro i
    have bound := (abs_le.mp (h i)).2
    dsimp only [P,D] at *
    linarith

end Green51SparseOrbitCounts

#print axioms Green51SparseOrbitCounts.unit_point_law
