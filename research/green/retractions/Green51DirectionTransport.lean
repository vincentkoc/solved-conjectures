import Green51RelationAssignment

/-! # Preserving the signature cuts under a circuit assignment -/

namespace Green51RelationAssignment
open Finset Green53ParityThreshold Green51GirthFrame Green51SignaturePacking Green51DirectionCapacity
open scoped Classical symmDiff
variable {G : Type*} [AddCommGroup G] [Module F G] [DecidableEq G]

omit [DecidableEq G] in
/-- Applying a linear signature test commutes with grouping all contributions by destination. -/
theorem transport {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (α : ι → K) (β : κ → K) (dest : κ → ι)
    (balanced : ∀ i, (∑ j ∈ univ.filter (fun j => dest j = i), β j) = α i)
    (u : Fin 3) (g : ι → G) :
    (∑ j, test u (β j) • g (dest j)) = ∑ i, test u (α i) • g i := by
  classical
  calc
    _ = ∑ i, ∑ j ∈ univ.filter (fun j => dest j = i), test u (β j) • g (dest j) := by
      symm
      exact sum_fiberwise_of_maps_to (fun j (_ : j ∈ (univ : Finset κ)) => mem_univ (dest j)) _
    _ = _ := by
      apply sum_congr rfl
      intro i _
      have val := congrArg (test u) (balanced i)
      rw [map_sum] at val
      rw [←val,sum_smul]
      exact sum_congr rfl (fun j hj => by rw [(mem_filter.mp hj).2])

omit [DecidableEq G] in
/-- Filtering a sum by a binary test is multiplication by that test. -/
theorem filtered_sum {ι : Type*} (S : Finset ι) (a : ι → F) (g : ι → G) :
    (∑ x ∈ S.filter (fun x => a x = 1), g x) = ∑ x ∈ S, a x • g x := by
  rw [sum_filter]
  apply sum_congr rfl
  intro x _
  have bits : ∀ v : F, v = 0 ∨ v = 1 := by decide
  rcases bits (a x) with h | h <;> simp [h]

/-- The resulting assignment fixes the circuit and preserves all three indicated zero sums. -/
theorem circuit_map {D C : Finset G} (hC : ShortestOddCircuit D C) (sig : G → K)
    (rels : ∀ u, let R := D.filter (fun x => test u (sig x) = 1)
      Even R.card ∧ (∑ x ∈ R, x) = 0) :
    ∃ f : G → G, (∀ c ∈ C, f c = c) ∧ (∀ d ∈ D, f d ∈ C) ∧
      ∀ u, (∑ x ∈ D.filter (fun x => test u (sig x) = 1), f x) = 0 := by
  let O := D \ C
  obtain ⟨dest,hits⟩ := assign hC sig rels
  let f (x : G) := if h : x ∈ O then (dest ⟨x,h⟩ : G) else x
  have fixed (x : G) (hx : x ∈ C) : f x = x := by simp [f,O,hx]
  have out (j : O) : f j = dest j := by simp [f,j.property]
  refine ⟨f,fixed,?_,?_⟩
  · intro d hd
    by_cases ic : d ∈ C
    · rwa [fixed d ic]
    · have ho : d ∈ O := mem_sdiff.mpr ⟨hd,ic⟩
      exact (out ⟨d,ho⟩) ▸ (dest ⟨d,ho⟩).property
  · intro u
    rw [filtered_sum]
    have balance := transport (fun x : C => sig x) (fun x : O => sig x) dest hits u (fun x : C => (x:G))
    have outside : (∑ x ∈ O, test u (sig x) • f x) = ∑ x ∈ C, test u (sig x) • x := by
      rw [←sum_coe_sort O (fun x : G => test u (sig x) • f x),
        ←sum_coe_sort C (fun x : G => test u (sig x) • x)]
      simpa only [out] using balance
    have inside : (∑ x ∈ C, test u (sig x) • f x) = ∑ x ∈ C, test u (sig x) • x :=
      sum_congr rfl (fun x hx => by rw [fixed x hx])
    rw [←sum_sdiff hC.1,inside,outside,ZModModule.add_self]

end Green51RelationAssignment

#print axioms Green51RelationAssignment.transport
#print axioms Green51RelationAssignment.filtered_sum
#print axioms Green51RelationAssignment.circuit_map
