import Green51UniformTraceLabelLaw
import Green51SubsetLawTransport
import Green51SparsePowerCoverLaw

/-! # The entire surviving label set for sampled cubic graphs -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green51BalancedOmissions Green51SparseOrbitCounts
open Green51EvenRelationCovers Green51RandomCubicWindow Green51PowerOrbitOptima
open scoped Topology Classical

namespace Green51LabelledOmissions

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

noncomputable def rowLabels (D : Finset (K×K)) (w : F) {n : ℕ} (v : Fin n → Kˣ×K) : Finset (K×K) :=
  omitted D w (embedUnits n (sampleCoordinates v))

theorem row_label_test (D : Finset (K×K)) (w : F) {n : ℕ} (v : Fin n → Kˣ×K) (p : K×K) :
    p∈rowLabels D w v ↔ p∈D ∧ ∀ i,
      Algebra.trace F K (((v i).2/((v i).1:K))*p.1+p.2/((v i).1:K))=w := by
  classical
  rw [rowLabels,omitted_mem]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  rw [←normalized_trace p v i]
  change Algebra.trace F K ((sampleCoordinates v i).2*p.1+((sampleCoordinates v i).1:K)*p.2)=w ↔ _
  rw [mul_comm (sampleCoordinates v i).2,mul_comm ((sampleCoordinates v i).1:K)]
  rfl

theorem row_variation_bound (D : Finset (K×K)) (w : F) (n : ℕ) :
    variation (rowLabels (n:=n) D w) (coinSet D n) ≤
      (n:ℝ)/Fintype.card K+variation (omitted (n:=n) D w) (coinSet D n) := by
  classical
  apply variation_le
  intro A
  let P := fun u : Fin n → K×K => omitted D w u∈A
  have same := event_equivalence (sampleCoordinates (I:=Fin n) (K:=K)) (fun v => P (embedUnits n v))
  have h := puncture_error (K:=K) n P
  have base := event_le_variation (omitted (n:=n) D w) (coinSet D n) A
  change |event_mean (fun v => P (embedUnits n (sampleCoordinates v)))-_|≤_
  rw [same]
  refine (abs_sub_le _ (event_mean P) _).trans (add_le_add h ?_)
  exact base

theorem sparse_label_variation {K : ℕ → Type*} [∀ i,Field (K i)] [∀ i,Fintype (K i)]
    [∀ i,CharP (K i) 2] [∀ i,Algebra F (K i)] (m e n : ℕ → ℕ) (w : ℕ → F)
    (go : Tendsto m atTop atTop) (hm : ∀ i,2 ≤ m i) (dim : ∀ i,Fintype.card (K i)=2^m i)
    (thin : Tendsto (fun i => ((orbit (K i) (2^(e i+m i)-3)).card:ℝ)/Fintype.card (K i))
      atTop (𝓝 0)) {lam : ℝ} (positive : 0 < lam)
    (scale : Tendsto (fun i => (Fintype.card (K i):ℝ)*(orbit (K i) (2^(e i+m i)-3)).card/
      (2:ℝ)^(n i)) atTop (𝓝 lam)) :
    Tendsto (fun i => variation (rowLabels (n:=n i) (cells (K i) (2^(e i+m i)-3)) (w i))
      (coinSet (cells (K i) (2^(e i+m i)-3)) (n i))) atTop (𝓝 0) := by
  let j := fun i => 2^(e i+m i)-3
  have pj (i : ℕ) : 0 < j i := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ e i+m i by have := hm i;omega)
    dsimp [j]
    omega
  have scaled : Tendsto (fun i => ((cells (K i) (j i)).card:ℝ)*rate (n i)) atTop (𝓝 lam) := by
    convert scale using 1
    funext i
    simp only [cells,card_product,card_univ,Nat.cast_mul,j,rate]
    ring
  obtain ⟨rare,remove⟩ := automatic_scales j m n go dim positive scaled
  have mix : Tendsto (fun i => orbitError (K i) (j i)) atTop (𝓝 0) := by
    simpa only [orbitError,j,add_zero] using thin.add (sparse_index_limit m e go hm dim)
  have full := uniform_trace_variation (fun i => cells (K i) (j i)) w n _ lam (fun i => no_zero_cell _)
    (fun i => by unfold orbitError;positivity) (fun i => orbit_cell_budget (pj i)) scaled rare mix
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _ (fun i => variation_nonneg _ _)
    (fun i => row_variation_bound (cells (K i) (j i)) (w i) (n i))
  simpa only [add_zero] using remove.add full

end Green51LabelledOmissions

#print axioms Green51LabelledOmissions.rowLabels
#print axioms Green51LabelledOmissions.row_label_test
#print axioms Green51LabelledOmissions.row_variation_bound
#print axioms Green51LabelledOmissions.sparse_label_variation
