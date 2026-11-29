import Green51OddCircuitBasis

/-! # Extending assignments that preserve binary direction relations -/

open Finset Green53ParityThreshold
namespace Green51DirectionRelations

variable {G H : Type*} [AddCommGroup G] [Module F G] [AddCommGroup H] [Module F H]
variable {ι : Type*} [Fintype ι]

/-- A binary coefficient vector is the indicator of its nonzero support. -/
theorem combination_support (v : ι → G) (x : ι → F) :
    Fintype.linearCombination F v x = ∑ i ∈ univ.filter (fun i => x i = 1), v i := by
  classical
  rw [Fintype.linearCombination_apply, sum_filter]
  apply sum_congr rfl
  intro i _
  have bits : ∀ b : F, b = 0 ∨ b = 1 := by decide
  rcases bits (x i) with h | h <;> simp [h]

/-- An assignment extends linearly exactly when it takes every zero-sum subset to zero. -/
theorem extend_iff (v : ι → G) (w : ι → H) :
    (∃ L : G →ₗ[F] H, ∀ i, L (v i) = w i) ↔
      ∀ S : Finset ι, (∑ i ∈ S, v i) = 0 → (∑ i ∈ S, w i) = 0 := by
  classical
  constructor
  · rintro ⟨L, hL⟩ S hS
    simpa [map_sum, hL] using congrArg L hS
  · intro rel
    let A := Fintype.linearCombination F v
    let B := Fintype.linearCombination F w
    have incl : LinearMap.ker A ≤ LinearMap.ker B := by
      intro x hx
      change Fintype.linearCombination F w x = 0
      rw [combination_support]
      apply rel
      rwa [←combination_support]
    let C := (A.ker.liftQ B incl).comp A.quotKerEquivRange.symm.toLinearMap
    obtain ⟨L, hL⟩ := C.exists_extend
    have agree (x : ι → F) : L (A x) = B x := by
      have h := LinearMap.congr_fun hL (A.rangeRestrict x)
      change L (A x) = (A.ker.liftQ B incl) (A.quotKerEquivRange.symm (A.rangeRestrict x)) at h
      have eq : A.quotKerEquivRange.symm (A.rangeRestrict x) = A.ker.mkQ x :=
        A.quotKerEquivRange_symm_apply_image x _
      rw [eq] at h
      exact h
    exact ⟨L, fun i => by simpa [A,B] using agree (Pi.single i 1)⟩

/-- The extension test on a finite set of actual group elements. -/
theorem extend_on (D : Finset G) (w : G → H)
    (rel : ∀ S ⊆ D, (∑ i ∈ S, i) = 0 → (∑ i ∈ S, w i) = 0) :
    ∃ L : G →ₗ[F] H, ∀ i ∈ D, L i = w i := by
  classical
  obtain ⟨L, eq⟩ := (extend_iff (fun i : D => (i:G)) (fun i : D => w i)).2 (by
    intro S hS
    let e : D ↪ G := Function.Embedding.subtype _
    have sub : S.map e ⊆ D := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      exact i.property
    have h := rel (S.map e) sub (by simpa [e] using hS)
    simpa [e] using h)
  exact ⟨L, fun i hi => eq ⟨i,hi⟩⟩

end Green51DirectionRelations

#print axioms Green51DirectionRelations.combination_support
#print axioms Green51DirectionRelations.extend_iff
#print axioms Green51DirectionRelations.extend_on
