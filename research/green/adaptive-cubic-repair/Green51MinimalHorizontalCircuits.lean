import Green51BinaryRankPartition

/-! # Minimal nonempty zero sums in binary vector spaces -/

open scoped Pointwise

open Finset Green51FibreBalance Green51SparseOrbitCounts
open scoped Classical BigOperators

namespace Green51AdaptiveShearRepair

variable {ι V : Type*} [AddCommGroup V] [Module F V]

theorem binary_independence (x : ι → V) :
    LinearIndependent F x ↔ ∀ T : Finset ι,(∑ i∈T,x i)=0 → T=∅ := by
  classical
  constructor
  · intro ind T zero
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have z := (linearIndependent_iff'.mp ind) T (fun _ => (1:F)) (by simpa using zero) i hi
    exact one_ne_zero z
  · intro free
    apply linearIndependent_iff'.mpr
    intro S g zero i hi
    let T := S.filter (fun i => g i=1)
    have eq : (∑ i∈T,x i)=∑ i∈S,g i • x i := by
      rw [sum_filter]
      apply sum_congr rfl
      intro j _
      rcases (show ∀ c : F,c=0 ∨ c=1 from by decide) (g j) with z|o
      · simp [z]
      · simp [o]
    have empty := free T (eq.trans zero)
    by_contra nz
    have one := ((show ∀ c : F,c=0 ∨ c=1 from by decide) (g i)).resolve_left nz
    have hit : i∈T := mem_filter.mpr ⟨hi,one⟩
    rw [empty] at hit
    exact notMem_empty i hit

noncomputable def circuit (T : Finset V) : Prop :=
  T.Nonempty ∧ (∑ v∈T,v)=0 ∧ ∀ U⊆T,U.Nonempty → (∑ v∈U,v)=0 → T⊆U

theorem minimal_circuit (T : Finset V) (ne : T.Nonempty) (zero : (∑ v∈T,v)=0) :
    ∃ C⊆T,circuit C := by
  classical
  let B := T.powerset.filter (fun S => S.Nonempty ∧ (∑ v∈S,v)=0)
  have hit : T∈B := mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl),ne,zero⟩
  obtain ⟨C,hC,small⟩ := exists_min_image B card ⟨T,hit⟩
  obtain ⟨sub,cn,cz⟩ := mem_filter.mp hC
  refine ⟨C,mem_powerset.mp sub,cn,cz,?_⟩
  intro U uc un uz
  have uB : U∈B := mem_filter.mpr ⟨mem_powerset.mpr (uc.trans (mem_powerset.mp sub)),un,uz⟩
  exact (eq_of_subset_of_card_le uc (small U uB)).ge

theorem erase_independent (T : Finset V) (h : circuit T) {a : V} (ha : a∈T) :
    LinearIndependent F (fun x : T.erase a => (x:V)) := by
  classical
  apply (binary_independence _).mpr
  intro S hz
  by_contra hn
  let U := S.image (fun x : T.erase a => (x:V))
  have sumU : (∑ v∈U,v)=0 := by simpa only [U,sum_image (fun _ _ _ _ he => Subtype.ext he)] using hz
  have sub : U ⊆ T.erase a := by
    intro v hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    exact x.property
  have ne : U.Nonempty := (nonempty_iff_ne_empty.mpr hn).image _
  have ac := h.2.2 U (sub.trans (erase_subset _ _)) ne sumU ha
  exact (notMem_erase a T) (sub ac)

end Green51AdaptiveShearRepair

#print axioms Green51AdaptiveShearRepair.binary_independence
#print axioms Green51AdaptiveShearRepair.circuit
#print axioms Green51AdaptiveShearRepair.minimal_circuit
#print axioms Green51AdaptiveShearRepair.erase_independent
