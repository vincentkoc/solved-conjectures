import FormalConjectures.GreensOpenProblems.«49»

/-! # Information coordinates for binary subspaces

Restriction to a minimal separating set of coordinates is a linear equivalence.
This is the full-projection step used in Green and Tao's Hamming-ball example.
-/

open Finset
open scoped Classical

namespace Green49CosetInformationSets

abbrev F := ZMod 2

/-- Read the coordinates in `J` on the given subspace. -/
def readMap {n : ℕ} (W : Submodule F (𝔽₂ n)) (J : Finset (Fin n)) :
    W →ₗ[F] (J → F) := (LinearMap.pi fun j : J => LinearMap.proj (R := F) j.val).comp W.subtype

/-- Every binary subspace admits a coordinate information set of its own dimension. -/
theorem exists_information_set {n : ℕ} (W : Submodule F (𝔽₂ n)) :
    ∃ J : Finset (Fin n), J.card = Module.finrank F W ∧ Function.Bijective (readMap W J) := by
  classical
  let S := (univ : Finset (Finset (Fin n))).filter (fun J => Function.Injective (readMap W J))
  have all_mem : univ ∈ S := by
    apply mem_filter.mpr
    refine ⟨mem_univ _, fun x y eq => Subtype.ext (funext fun i => ?_)⟩
    exact congrFun eq (⟨i, mem_univ _⟩ : (univ : Finset (Fin n)))
  obtain ⟨J, hJ, minimal⟩ := exists_min_image S card ⟨univ, all_mem⟩
  have inj := (mem_filter.mp hJ).2
  have column (j : J) : ∃ w : W, readMap W J w = Pi.single j 1 := by
    have bad : ¬Function.Injective (readMap W (J.erase j.val)) := by
      intro ok
      have le := minimal _ (mem_filter.mpr ⟨mem_univ _, ok⟩)
      exact (card_erase_lt_of_mem j.property).not_ge le
    rw [injective_iff_map_eq_zero] at bad
    push Not at bad
    obtain ⟨w, hw, nw⟩ := bad
    have off (i : J) (ne : i ≠ j) : w.val i.val = 0 := by
      exact congrFun hw (⟨i.val, mem_erase.mpr ⟨fun h => ne (Subtype.ext h), i.property⟩⟩ :
        J.erase j.val)
    have on : w.val j.val ≠ 0 := by
      intro hz
      apply nw
      apply inj
      ext i
      change w.val i.val = 0
      by_cases eq : i = j
      · simpa [eq] using hz
      · exact off i eq
    have one : w.val j.val = 1 := ((show ∀ x : F, x = 0 ∨ x = 1 from by decide) _).resolve_left on
    refine ⟨w, funext fun i => ?_⟩
    by_cases eq : i = j
    · subst i
      simpa [readMap] using one
    · simpa [readMap, Pi.single_eq_of_ne eq] using off i eq
  have onto : Function.Surjective (readMap W J) := by
    intro y
    change y ∈ LinearMap.range (readMap W J)
    rw [← Finset.univ_sum_single y]
    apply Submodule.sum_mem
    intro j _
    obtain ⟨w, hw⟩ := column j
    refine ⟨y j • w, ?_⟩
    rw [map_smul, hw]
    ext i
    by_cases eq : i = j
    · subst i
      simp
    · simp [Pi.single_eq_of_ne eq]
  have bij := And.intro inj onto
  have dim := (LinearEquiv.ofBijective (readMap W J) bij).finrank_eq
  exact ⟨J, by simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using dim.symm, bij⟩

end Green49CosetInformationSets

#print axioms Green49CosetInformationSets.exists_information_set
