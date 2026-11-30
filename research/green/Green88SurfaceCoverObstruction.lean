import Green88AlgebraicGridPowerSaving

/-! The same incidence bound applies to unions of independently parametrized
surfaces. The diagonal witnesses the sharp exponent for a single plane. -/

namespace Green88SurfaceCoverObstruction

open Green88QuadraticGradientColours Green88RealQuadraticFields Green88MonotoneSurfaceGrids
open Green88AlgebraicGridPowerSaving Arxiv.«1609.08688»

theorem cover_bound {N : ℕ} {S : Finset (Fin 3 → Fin N)}
    (hp : (S : Set (Fin 3 → Fin N)).Pairwise IsComparable₂)
    {ι : Type*} (I : Finset ι) (pieces : ι → Finset (Fin 3 → Fin N))
    (hs : ∀ i ∈ I, onSurface (pieces i)) (covers : S ⊆ I.biUnion pieces) :
    S.card ≤ I.card * (6 * N) := by
  classical
  let T (i : ι) := S ∩ pieces i
  have hb (i : ι) (hi : i ∈ I) : (T i).card ≤ 6 * N := by
    obtain ⟨e, Q, c, he, hn, hz⟩ := hs i hi
    refine grid_bound ?_ e he Q c hn ?_
    · intro x hx y hy ne
      exact hp (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1 ne
    · intro x hx
      exact hz x (Finset.mem_inter.mp hx).2
  have incl : S ⊆ I.biUnion T := by
    intro x hx
    obtain ⟨i, hi, hm⟩ := Finset.mem_biUnion.mp (covers hx)
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_inter.mpr ⟨hx, hm⟩⟩
  calc
    S.card ≤ (I.biUnion T).card := Finset.card_le_card incl
    _ ≤ ∑ i ∈ I, (T i).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ I, 6 * N := Finset.sum_le_sum hb
    _ = I.card * (6 * N) := by simp

theorem diagonal_lower (N : ℕ) :
    ∃ S : Finset (Fin 3 → Fin N), (S : Set (Fin 3 → Fin N)).Pairwise IsComparable₂ ∧
      onSurface S ∧ S.card = N := by
  classical
  let f (i : Fin N) (_ : Fin 3) := i
  refine ⟨Finset.univ.image f, ?_, ?_, ?_⟩
  · intro x hx y hy ne
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
    rcases lt_or_gt_of_ne (fun h : a = b => ne (congrArg f h)) with h | h
    · exact Or.inl ⟨0, 1, by decide, h, h⟩
    · exact Or.inr ⟨0, 1, by decide, h, h⟩
  · let Q : Quad := ⟨0, ![1, -1, 0], 0⟩
    let e (_ : Fin 3) (i : Fin N) := (i.val : ℝ)
    refine ⟨e, Q, 0, ?_, ⟨![1,0,0], ?_⟩, ?_⟩
    · intro i a b hab
      change (a.val : ℝ) < (b.val : ℝ)
      exact_mod_cast (show a.val < b.val from hab)
    · simp [twisted, eval, Q, Fin.sum_univ_three, Matrix.cons_val_two]
    · intro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      simp [twisted, eval, Q, realize, e, f, Fin.sum_univ_three]
  · have hinj : Function.Injective f := fun _ _ h => congrFun h 0
    simp [Finset.card_image_of_injective _ hinj]

end Green88SurfaceCoverObstruction

#print axioms Green88SurfaceCoverObstruction.cover_bound
#print axioms Green88SurfaceCoverObstruction.diagonal_lower
