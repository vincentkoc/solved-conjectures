import Green51ExponentialCircuitBudget

/-! # A quantitative rank estimate before the critical window -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green51SparseOrbitCounts Green51LabelledOmissions Green51LabelledCoverPaths
open Green51BalancedOmissions Green51PowerOrbitOptima Green51RandomCubicWindow Green51EvenRelationCovers
open scoped Classical Topology

namespace Green51AdaptiveShearRepair

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

theorem projection_budget {j : ℕ} (pos : 0<j) (w : F) (n : ℕ) :
    let H := orbit K j
    let q := (Fintype.card K:ℝ)
    let μ := (H.card:ℝ)*(q*rate n)
    event_mean (fun v => weakProjection H univ (rowLabels (n:=n) (cells K j) w v)) ≤
      (n:ℝ)/q+q*rate n+orbitError K j*Real.exp μ := by
  let H := orbit K j
  let P := fun u : Fin n → K×K => weakProjection H univ (omitted (cells K j) w u)
  have eq := event_equivalence (sampleCoordinates (I:=Fin n) (K:=K)) (fun v => P (embedUnits n v))
  have cut := (abs_le.mp (puncture_error n P)).2
  have raw := full_projection_bound (K:=K) pos w n
  change event_mean (fun x => P (embedUnits n (sampleCoordinates x))) ≤ _
  rw [eq]
  have high := add_le_add_left raw ((n:ℝ)/Fintype.card K)
  linarith

theorem projection_limit {K : ℕ → Type*} [∀ i,Field (K i)] [∀ i,Fintype (K i)]
    [∀ i,CharP (K i) 2] [∀ i,Algebra F (K i)]
    (j n : ℕ → ℕ) (w : ℕ → F) (pos : ∀ i,0<j i)
    (puncture : Tendsto (fun i => (n i:ℝ)/Fintype.card (K i)) atTop (𝓝 0))
    (difference : Tendsto (fun i => (Fintype.card (K i):ℝ)*rate (n i)) atTop (𝓝 0))
    (budget : Tendsto (fun i => orbitError (K i) (j i)*
      Real.exp (((orbit (K i) (j i)).card:ℝ)*(Fintype.card (K i)*rate (n i)))) atTop (𝓝 0)) :
    Tendsto (fun i => event_mean (fun v => weakProjection (orbit (K i) (j i)) univ
      (rowLabels (n:=n i) (cells (K i) (j i)) (w i) v))) atTop (𝓝 0) := by
  refine squeeze_zero ?_ (fun i => projection_budget (pos i) (w i) (n i)) ?_
  · intro i
    rw [event_card]
    positivity
  · simpa only [zero_add] using (puncture.add difference).add budget

end Green51AdaptiveShearRepair

#print axioms Green51AdaptiveShearRepair.projection_budget
#print axioms Green51AdaptiveShearRepair.projection_limit
