import Green51UpperLayerDirections
import Green50Sharp

/-! # Affine flats and odd covers of increasing direction sets -/

open Finset Green53ParityThreshold
open scoped Classical Pointwise
namespace Green51TopLayers

/-- Coordinate kernels of a fixed size test all upward closed sets. -/
def Upward {n : ℕ} (D : Finset (𝔽₂ n)) : Prop :=
  ∀ x ∈ D, ∀ y, zeros y ⊆ zeros x → y ∈ D

theorem top_upward (n d : ℕ) : Upward (topLayers n d) := by
  intro x hx y sub
  exact mem_filter.mpr ⟨mem_univ _, (card_le_card sub).trans (mem_filter.mp hx).2⟩

/-- The upper layers meet every coset whose dimension is at least `n - d`. -/
theorem top_meets {n d : ℕ} (W : Submodule F (𝔽₂ n)) (v : 𝔽₂ n)
    (large : n ≤ Module.finrank F W + d) :
    ∃ y ∈ v +ᵥ (W : Set (𝔽₂ n)), y ∈ topLayers n d := by
  obtain ⟨y, hy, size⟩ := Green50Sharp.max_weight W v
  change Module.finrank F W ≤ (Green50Sharp.supp y).card at size
  refine ⟨y, hy, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  have comp : zeros y = (Green50Sharp.supp y)ᶜ := by
    ext i
    simp [zeros, Green50Sharp.supp]
  rw [comp, card_compl, Fintype.card_fin]
  omega

/-- Among upward closed families, the upper layers form the least family meeting all such flats. -/
theorem hits_iff {n d : ℕ} (D : Finset (𝔽₂ n)) (up : Upward D) :
    (∀ W : Submodule F (𝔽₂ n), n ≤ Module.finrank F W + d →
      ∃ x ∈ W, x ∈ D) ↔ topLayers n d ⊆ D := by
  constructor
  · intro hit x hx
    let S := zeros x
    let L : 𝔽₂ n →ₗ[F] (S → F) := LinearMap.pi fun i => LinearMap.proj i.val
    have eq := L.finrank_range_add_finrank_ker
    have le := Submodule.finrank_le (LinearMap.range L)
    have hS : S.card ≤ d := (mem_filter.mp hx).2
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_fin] at eq le
    obtain ⟨y, hy, hD⟩ := hit L.ker (by omega)
    apply up y hD x
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, congrFun (LinearMap.mem_ker.mp hy) (⟨i, hi⟩ : S)⟩
  · intro sub W dim
    obtain ⟨y, hy, h⟩ := top_meets W 0 dim
    exact ⟨y, by simpa using hy, sub h⟩

/-- Every linear map to two binary coordinates kills a direction having at most two zeros. -/
theorem two_kernel {n : ℕ} (f : 𝔽₂ n →ₗ[F] F × F) :
    ∃ x ∈ topLayers n 2, f x = 0 := by
  have dim := f.finrank_range_add_finrank_ker
  have le := Submodule.finrank_le (LinearMap.range f)
  have two : Module.finrank F (F × F) = 2 := by simp
  rw [two] at le
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at dim
  obtain ⟨x, hx, h⟩ := top_meets f.ker 0 (d:=2) (by omega)
  exact ⟨x, h, LinearMap.mem_ker.mp (by simpa using hx)⟩

/-- For upward closed directions, an odd zero word is equivalent to a cover by zero sets of the same length. -/
theorem word_iff_cover {n g : ℕ} (D : Finset (𝔽₂ n)) (up : Upward D) (odd : Odd g) :
    (∃ xs : Fin g → 𝔽₂ n, (∀ i, xs i ∈ D) ∧ (∑ i, xs i) = 0) ↔
    ∃ xs : Fin g → 𝔽₂ n, (∀ i, xs i ∈ D) ∧ ∀ j, ∃ i, j ∈ zeros (xs i) := by
  classical
  constructor
  · rintro ⟨xs, inD, zero⟩
    refine ⟨xs, inD, ?_⟩
    intro j
    by_contra! absent
    have one (i : Fin g) : xs i j = 1 := by
      apply ((show ∀ b : F, b = 0 ∨ b = 1 from by decide) _).resolve_left
      simpa [zeros] using absent i
    have eq := congrFun zero j
    simp only [Finset.sum_apply, one, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Pi.zero_apply] at eq
    have dvd := (ZMod.natCast_eq_zero_iff g 2).mp eq
    exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr dvd)
  · rintro ⟨xs, inD, cover⟩
    choose owner owned using cover
    let part (i : Fin g) : Finset (Fin n) := univ.filter fun j => owner j = i
    refine ⟨fun i => off (part i), ?_, ?_⟩
    · intro i
      apply up (xs i) (inD i)
      rw [zeros_off]
      intro j hj
      exact (mem_filter.mp hj).2 ▸ owned j
    · funext j
      rw [Finset.sum_apply, ← add_sum_erase _ _ (mem_univ (owner j))]
      have one (i : Fin g) (hi : i ∈ univ.erase (owner j)) : off (part i) j = 1 := by
        simp [off, part, (ne_of_mem_erase hi).symm]
      rw [sum_eq_card_nsmul one, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      simp only [off, part, mem_filter, mem_univ, and_self, ite_true, zero_add, nsmul_eq_mul, mul_one,
        Pi.zero_apply, ZMod.natCast_eq_zero_iff]
      obtain ⟨t, ht⟩ := odd
      exact ⟨t, by omega⟩

end Green51TopLayers

#print axioms Green51TopLayers.Upward
#print axioms Green51TopLayers.top_upward
#print axioms Green51TopLayers.top_meets
#print axioms Green51TopLayers.hits_iff
#print axioms Green51TopLayers.two_kernel
#print axioms Green51TopLayers.word_iff_cover
