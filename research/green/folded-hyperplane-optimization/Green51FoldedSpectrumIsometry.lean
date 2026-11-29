import Green51FoldedEdgeMinima
import Green51FoldedCircuitRelabellings

/-! # Invariance of the folded-cube edge spectrum under choice of circuit -/

open scoped Pointwise

open Finset Green50Downsets Green51PopularLayers Green51GirthFrame Green53ParityThreshold Module
open scoped Classical
namespace Green51FoldedBalance

theorem mapped_edges {h : ℕ} {C D : Finset (Cube h)} (π : C ≃ D) (e : Cube h ≃ₗ[F] Cube h)
    (law : ∀ i : C,e i.val=(π i).val) (A : Finset (Cube h)) :
    edgeCount D (A.map e.toEquiv.toEmbedding)=edgeCount C A := by
  unfold edgeCount
  rw [←Equiv.sum_comp π]
  apply sum_congr rfl
  intro i _
  rw [←law,map_pairs,card_map]

theorem spectrum_of_dimension {h k : ℕ} {C D : Finset (Cube h)} (c : ShortestOddCircuit C C)
    (d : ShortestOddCircuit D D) (span : Submodule.span F (C : Set (Cube h))=⊤)
    (full : Submodule.span F (D : Set (Cube h))=⊤) (cap : k≤2^h) :
    leastEdges C k=leastEdges D k := by
  have eq : Fintype.card C=Fintype.card D := by
    have left := circuit_rank c
    have right := circuit_rank d
    rw [span] at left
    rw [full] at right
    simpa using (show C.card=D.card by omega)
  let π := Fintype.equivOfCardEq eq
  obtain ⟨e,law⟩ := transport c d span full π
  have bound {P Q : Finset (Cube h)} (σ : P ≃ Q) (u : Cube h ≃ₗ[F] Cube h)
      (maps : ∀ i : P,u i.val=(σ i).val) : leastEdges Q k≤leastEdges P k := by
    obtain ⟨A,sz,opt⟩ := attain P cap
    have upper := edges_le Q (A.map u.toEquiv.toEmbedding)
    rwa [card_map,sz,mapped_edges σ u maps,opt] at upper
  refine le_antisymm (bound π.symm e.symm ?_) (bound π e law)
  intro j
  apply e.injective
  rw [e.apply_symm_apply,law,π.apply_symm_apply]

end Green51FoldedBalance

#print axioms Green51FoldedBalance.mapped_edges
#print axioms Green51FoldedBalance.spectrum_of_dimension
