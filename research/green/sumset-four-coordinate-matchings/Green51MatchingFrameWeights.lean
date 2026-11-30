import Green51FourPrivateOutputs

/-! # Expansion inequalities on every subset of a perfect matching -/

open scoped Pointwise

open Finset Green51SixBlocks Green51CircuitMatching Green51MatchingFrequency
namespace Green51MatchingParityExtremum

def frameWeights (x : Fin 3 → Fin 4 → Bool) : Prop :=
    1 ≤ fourWeight (fun i => (x 0 i)) ∧
    1 ≤ fourWeight (fun i => (x 1 i)) ∧
    1 ≤ fourWeight (fun i => (x 2 i)) ∧
    2 ≤ fourWeight (fun i => (x 0 i ^^ x 1 i)) ∧
    2 ≤ fourWeight (fun i => (x 1 i ^^ x 2 i)) ∧
    2 ≤ fourWeight (fun i => (x 0 i ^^ x 2 i)) ∧
    3 ≤ fourWeight (fun i => (x 0 i ^^ x 1 i ^^ x 2 i))

theorem every_frame_grows {β : Type*} [DecidableEq β] (P : Finset β) (σ : Fin 4 ≃ (↑P : Type _))
    (Q : Edge → Finset β) (sub : ∀ e, Q e ⊆ P)
    (expand : ∀ M, IsMatching M → M.card≤(bits Q M).card) (b : Factor) :
    frameWeights (fun j i => decide ((σ i).val∈Q (edgeAt b j))) := by
  let e := edgeAt b
  let x (j : Fin 3) (i : Fin 4) := decide ((σ i).val∈Q (e j))
  have d01 : e 0≠e 1 := fun h => (by decide : (0:Fin 3)≠1) (edgeAt_inj b _ _ h)
  have d02 : e 0≠e 2 := fun h => (by decide : (0:Fin 3)≠2) (edgeAt_inj b _ _ h)
  have d12 : e 1≠e 2 := fun h => (by decide : (1:Fin 3)≠2) (edgeAt_inj b _ _ h)
  have atSite (j : Fin 3) : e j∈matching b := mem_image.mpr ⟨j,mem_univ _,rfl⟩
  have force (M : Finset Edge) (hm : M⊆matching b) :
      M.card≤ fourWeight (fun i => decide ((σ i).val∈bits Q M)) := by
    rw [←four_count P _ σ ((bits_subset _ _).trans (biUnion_subset.mpr (fun f _ => sub f)))]
    exact expand M (matching_mono (factors b).2 hm)
  change frameWeights x
  unfold frameWeights
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · have hm : {e 0} ⊆ matching b := by simpa only [singleton_subset_iff] using atSite 0
    have h := force {e 0} hm
    simpa [read_single,x,d01,d02,d12,Ne.symm d01,Ne.symm d02,Ne.symm d12] using h
  · have hm : {e 1} ⊆ matching b := by simpa only [singleton_subset_iff] using atSite 1
    have h := force {e 1} hm
    simpa [read_single,x,d01,d02,d12,Ne.symm d01,Ne.symm d02,Ne.symm d12] using h
  · have hm : {e 2} ⊆ matching b := by simpa only [singleton_subset_iff] using atSite 2
    have h := force {e 2} hm
    simpa [read_single,x,d01,d02,d12,Ne.symm d01,Ne.symm d02,Ne.symm d12] using h
  · have hm : {e 0,e 1} ⊆ matching b := by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro (atSite 0) (atSite 1)
    have h := force {e 0,e 1} hm
    simpa [read_pair,x,d01,d02,d12,Ne.symm d01,Ne.symm d02,Ne.symm d12] using h
  · have hm : {e 1,e 2} ⊆ matching b := by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro (atSite 1) (atSite 2)
    have h := force {e 1,e 2} hm
    simpa [read_pair,x,d01,d02,d12,Ne.symm d01,Ne.symm d02,Ne.symm d12] using h
  · have hm : {e 0,e 2} ⊆ matching b := by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro (atSite 0) (atSite 2)
    have h := force {e 0,e 2} hm
    simpa [read_pair,x,d01,d02,d12,Ne.symm d01,Ne.symm d02,Ne.symm d12] using h
  · have hm : {e 0,e 1,e 2} ⊆ matching b := by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro (atSite 0) (And.intro (atSite 1) (atSite 2))
    have h := force {e 0,e 1,e 2} hm
    simpa [read_triple,x,d01,d02,d12,Ne.symm d01,Ne.symm d02,Ne.symm d12] using h

end Green51MatchingParityExtremum

#print axioms Green51MatchingParityExtremum.every_frame_grows
