import Green51PhysicalOmissionLabels

/-! # Total variation for the complete nonvertical omission pattern -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green51RandomCubicWindow Green51PowerOrbitOptima
open scoped Classical Topology BigOperators

namespace Green51LabelledOmissions

variable {K : ℕ → Type*} [∀ i,Field (K i)] [∀ i,Fintype (K i)] [∀ i,CharP (K i) 2]
    [∀ i,Algebra F (K i)]

theorem graph_set_variation (m e n : ℕ → ℕ) (z : (i : ℕ) → Fin (n i) → K i)
    (go : Tendsto m atTop atTop) (hm : ∀ i,2 ≤ m i) (dim : ∀ i,Fintype.card (K i)=2^m i)
    (thin : Tendsto (fun i => ((orbit (K i) (2^(e i+m i)-3)).card:ℝ)/Fintype.card (K i))
      atTop (𝓝 0)) {lam : ℝ} (positive : 0 < lam)
    (scale : Tendsto (fun i => (Fintype.card (K i):ℝ)*(orbit (K i) (2^(e i+m i)-3)).card/
      (2:ℝ)^(n i)) atTop (𝓝 lam)) :
    Tendsto (fun i => variation (uncovered (z i) (e i)) (fun coins =>
      liftCells (K i) (2^(e i+m i)-3) (coinSet (cells (K i) (2^(e i+m i)-3)) (n i) coins)))
      atTop (𝓝 0) := by
  let j := fun i => 2^(e i+m i)-3
  let w := fun i => -(Algebra.trace F (K i) 1+1)
  have law := sparse_label_variation m e n w go hm dim thin positive scale
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds law (fun i => variation_nonneg _ _)
  intro i
  have eqv : uncovered (z i) (e i) = fun v => liftCells (K i) (j i)
      (rowLabels (cells (K i) (j i)) (w i) v) := by
    funext v
    exact uncovered_eq_lift (hm i) (dim i) (z i) (e i) v
  change variation (uncovered (z i) (e i))
      (fun coins => liftCells (K i) (j i) (coinSet (cells (K i) (j i)) (n i) coins)) ≤
    variation (rowLabels (n:=n i) (cells (K i) (j i)) (w i)) (coinSet (cells (K i) (j i)) (n i))
  rw [eqv]
  exact map_contracts _ _ (liftCells (K i) (j i))

end Green51LabelledOmissions

#print axioms Green51LabelledOmissions.graph_set_variation
