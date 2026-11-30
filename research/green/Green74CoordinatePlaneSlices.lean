import FormalConjectures.GreensOpenProblems.«74»

/-! Parallel coordinate planes bound the extremal function in dimension four. -/

namespace Green74CoordinatePlaneSlices

open Finset Module Submodule

/-- The plane with the first two coordinates fixed has at most two
independent difference directions. -/
theorem planar (s : Finset (Fin 4 → ℕ)) (b : ℕ × ℕ)
    (fixed : ∀ x ∈ s, (x 0,x 1) = b) :
    Coplanar ℝ (Green74.embed '' (s : Set (Fin 4 → ℕ))) := by
  let tailMap : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun x => ![0,0,x 0,x 1]
      map_add' := by intro x y; ext j; fin_cases j <;> simp
      map_smul' := by intro a x; ext j; fin_cases j <;> simp }
  apply coplanar_iff_finrank_le_two.mpr
  have sub : vectorSpan ℝ (Green74.embed '' (s : Set (Fin 4 → ℕ))) ≤
      LinearMap.range tailMap := by
    rw [vectorSpan_def]
    apply span_le.mpr
    rintro _ ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
    have h := (fixed x hx).trans (fixed y hy).symm
    have h₀ := congrArg Prod.fst h
    have h₁ := congrArg Prod.snd h
    refine ⟨![(x 2:ℝ)-(y 2:ℝ),(x 3:ℝ)-(y 3:ℝ)],?_⟩
    ext j
    fin_cases j <;> simp_all [tailMap,Green74.embed]
  exact (Submodule.finrank_mono sub).trans (tailMap.finrank_range_le.trans (by simp))

/-- Each of the `N²` slices contains at most four points. -/
theorem upper (N : ℕ) : Green74.maxNoFiveCoplanar 4 N ≤ 4*N^2 := by
  classical
  apply csSup_le'
  rintro m ⟨A,grid,rfl,cap⟩
  let f (x : Fin 4 → ℕ) := (x 0,x 1)
  let B := (Icc 1 N) ×ˢ (Icc 1 N)
  have mapped : (A : Set (Fin 4 → ℕ)).MapsTo f B := by
    intro x hx
    have g := Fintype.mem_piFinset.mp (grid hx)
    exact mem_product.mpr ⟨g 0,g 1⟩
  have size (b : ℕ × ℕ) : (A.filter fun x => f x = b).card ≤ 4 := by
    by_contra! big
    obtain ⟨s,sub,card⟩ := exists_subset_card_eq (show 5 ≤ _ from big)
    exact cap s (fun x hx => (mem_filter.mp (sub hx)).1) card
      (planar s b (fun x hx => (mem_filter.mp (sub hx)).2))
  calc
    _ = ∑ b ∈ B, (A.filter fun x => f x=b).card := card_eq_sum_card_fiberwise mapped
    _ ≤ ∑ _ ∈ B, 4 := sum_le_sum fun b _ => size b
    _ = _ := by simp [B]; ring

end Green74CoordinatePlaneSlices

#print axioms Green74CoordinatePlaneSlices.planar
#print axioms Green74CoordinatePlaneSlices.upper
