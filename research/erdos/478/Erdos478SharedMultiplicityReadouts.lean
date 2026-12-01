import Erdos478SampledMultiplicityCoefficients

/-! A finite grid of statistics of one mask estimates all requested
multiplicity cells at once. Its size enters the failure probability. -/
namespace Erdos478.MultiplicitySamples
open Finset BinomialReadout ThinnedImages
open scoped Classical

noncomputable def depth (e : ℝ) (j : ℕ) :=
  if h : 0<e then (atom_approximation j h).choose else 1

theorem depth_spec {e : ℝ} (ep : 0<e) (j : ℕ) : 0<depth e j ∧
    ∀ n : ℕ,|atomKernel j (depth e j) n-(if n=j then 1 else 0)|≤e := by
  simp only [depth,dif_pos ep]
  exact (atom_approximation j ep).choose_spec

noncomputable def requiredNodes (U : Finset ℕ) (M : ℕ → ℕ) : Finset ℝ :=
  U.biUnion (fun j ↦ (range ((cardinalPoly j).natDegree+1)).image (fun i ↦ node (M j+i)))

theorem required_mem (U : Finset ℕ) (M : ℕ → ℕ) {j i : ℕ} (hj : j∈U) (hi : i∈range ((cardinalPoly j).natDegree+1)) :
    node (M j+i)∈requiredNodes U M := mem_biUnion.mpr ⟨j,hj,mem_image_of_mem _ hi⟩

theorem required_range (U : Finset ℕ) (M : ℕ → ℕ) (positive : ∀ j∈U,0<M j) :
    ∀ z∈requiredNodes U M,0≤z ∧ z≤1/2 := by
  intro z hz
  obtain ⟨j,hj,hiz⟩ := mem_biUnion.mp hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp hiz
  refine ⟨(node_pos _).le,?_⟩
  have pos := positive j hj
  exact (node_antitone.antitone (show 1≤M j+i by omega)).trans_eq (by norm_num [node])

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

noncomputable def sampledCell (Y : Finset β) (f : α → β) (s : ℝ) (k j M : ℕ) (J : Finset α) :=
  extractAtom j M (fun z ↦ readTransform Y f (s/(1-z)) k J)

omit [DecidableEq α] in
theorem cell_deviation (V : Finset α) (Y : Finset β) (f : α → β) (s : ℝ) (k j M : ℕ) (J : Finset α) {e δ : ℝ}
    (kernel : ∀ n : ℕ,|atomKernel j M n-(if n=j then 1 else 0)|≤e)
    (obs : ∀ i∈range ((cardinalPoly j).natDegree+1),
      let z := node (M+i)
      |readTransform Y f (s/(1-z)) k J-populationTransform V Y f z|≤δ) :
    |sampledCell Y f s k j M J-(multiplicity V Y f j:ℝ)|≤amplification j M*δ+Y.card*e := by
  exact (abs_sub_le _ (extractAtom j M (populationTransform V Y f)) _).trans
    (add_le_add (extraction_error j M _ _ δ obs) (population_atom_bias V Y f j M kernel))

theorem cell_family_risk (V : Finset α) (Y : Finset β) (f : α → β) (covers : V.image f⊆Y)
    (U : Finset ℕ) {e : ℝ} (ep : 0<e) {m k : ℕ} (mp : 0<m) (fit : 2*m≤k)
    {s : ℝ} (floorRate : rate k m≤s) (small : s≤1/4) :
    chance V s (fun J ↦ ∃ j∈U,amplification j (depth e j)*(V.card*tolerance m)+Y.card*e <
      |sampledCell Y f s k j (depth e j) J-(multiplicity V Y f j:ℝ)|)≤
      (requiredNodes U (depth e)).card*(2*Real.exp (-(V.card:ℝ)/(threshold k))) := by
  have sp := (rate_range mp fit).1.trans_le floorRate
  have h := grid_error V Y f covers _ (required_range U _ (fun j _ ↦ (depth_spec ep j).1)) mp fit floorRate small
  apply (chance_mono V sp.le (by linarith) ?_).trans h
  intro J _ bad
  by_contra! good
  obtain ⟨j,hj,fails⟩ := bad
  exact (not_lt_of_ge (cell_deviation V Y f s k j _ J (depth_spec ep j).2 (fun i hi ↦ (good _ (required_mem U _ hj hi)).le))) fails

end Erdos478.MultiplicitySamples

#print axioms Erdos478.MultiplicitySamples.depth
#print axioms Erdos478.MultiplicitySamples.depth_spec
#print axioms Erdos478.MultiplicitySamples.requiredNodes
#print axioms Erdos478.MultiplicitySamples.required_mem
#print axioms Erdos478.MultiplicitySamples.required_range
#print axioms Erdos478.MultiplicitySamples.sampledCell
#print axioms Erdos478.MultiplicitySamples.cell_deviation
#print axioms Erdos478.MultiplicitySamples.cell_family_risk
