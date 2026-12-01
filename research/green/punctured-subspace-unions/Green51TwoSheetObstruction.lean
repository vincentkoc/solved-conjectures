import Green51PairedSheetCollision

/-! # A punctured vertical subspace complement requires at least three sumsets -/

open scoped Pointwise

open Green51FibreGraphs Finset
open scoped Classical Pointwise

namespace Green51PunctureUnions

theorem tagged_surjective {X Y : Type*} [AddCommGroup X] [Module F X]
    [AddCommGroup Y] [Module F Y] [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : F → X → Y) (all : hits f) (size : Fintype.card X=Fintype.card Y)
    (h : X×F) (non : h ≠ 0) (v : Y) :
    ∃ z : X×F,f z.2 z.1 + f (z+h).2 (z+h).1 = v := by
  rcases h with ⟨d,i⟩
  by_cases hi : i=0
  · subst i
    have nd : d ≠ 0 := fun e => non (Prod.ext e rfl)
    obtain ⟨j,x,ok⟩ := all d nd v
    exact ⟨(x,j),by simpa using ok⟩
  · have one : i=1 := by
      have bit : ∀ b : F,b ≠ 0 → b=1 := by decide
      exact bit _ hi
    subst i
    obtain ⟨x,ok⟩ := (mixed_permutation f all size d).2 v
    exact ⟨(x,0),by simpa using ok⟩

theorem two_impossible (m : ℕ) (large : 2 ≤ m) :
    ¬∃ B : F → Finset (Cube m×Cube m),covers B := by
  classical
  rintro ⟨B,hB⟩
  obtain ⟨f,hf⟩ := extend_roots B hB
  let e : Cube (m+1) ≃ₗ[F] (Cube m×F) := LinearEquiv.ofFinrankEq (R := F) _ _ (by
    change Module.finrank F (Cube (m+1)) = Module.finrank F (Cube m×F)
    simp [Cube,Module.finrank_prod,Module.finrank_fin_fun,F])
  let g (x : Cube (m+1)) := f (e x).2 (e x).1
  have all : hits (fun _ : Unit => g) := by
    intro d nd v
    have nz : e d ≠ 0 := fun eq => nd (e.map_eq_zero_iff.mp eq)
    obtain ⟨p,ok⟩ := tagged_surjective f hf rfl (e d) nz v
    exact ⟨(),e.symm p,by simpa [g] using ok⟩
  have cover := graph_hits _ all
  apply smaller_impossible m large (graph g)
  intro x v
  simpa [covers] using cover x v

end Green51PunctureUnions

#print axioms Green51PunctureUnions.tagged_surjective
#print axioms Green51PunctureUnions.two_impossible
