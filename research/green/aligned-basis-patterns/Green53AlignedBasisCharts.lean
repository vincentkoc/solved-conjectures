import Green53AlignedBallPatterns

/-! # Changing the reference basis for pattern avoidance -/

open scoped Pointwise

namespace Green53AlignedBallPatterns
open Finset
open scoped Classical
variable {J I P G : Type*} [Fintype J] [Fintype I] [Fintype P]
  [AddCommGroup G] [Module F G] [Fintype G]

noncomputable def reference_outside (b : I → G ≃ₗ[F] (J → F)) (c : I → G) (R : ℕ) : Finset G :=
  univ.filter fun x => ∀ i, R<hammingDist (b i x) (b i (c i))

/-- Patterns, erasures and all centres are in the original space. The common
agreement subspace is specified in the chosen reference coordinates. -/
theorem reference_count (a : G ≃ₗ[F] (J → F)) (W : Submodule F (J → F))
    (b : I → G ≃ₗ[F] (J → F)) (π : I → Equiv.Perm J)
    (agree : ∀ i h, a h∈W → ∀ j, b i h j=a h (π i j))
    (c : I → G) (p : P → G) (T : Finset G) (R : ℕ)
    (room : 2*R+Fintype.card I*Fintype.card P+Module.finrank F ((J → F) ⧸ W)<Fintype.card J) :
    2^Fintype.card J ≤ (Fintype.card J+1)^(2^(Fintype.card I*Fintype.card P))*
      ((univ.filter (fun x : G => ∀ v, x+p v∈reference_outside b c R \ T)).card + Fintype.card P*T.card) := by
  classical
  let b' (i : I) := a.symm.trans (b i)
  have ok (i) (h : J → F) (mem : h∈W) (j) : b' i h j=h (π i j) := by
    simpa [b'] using agree i (a.symm h) (by simpa using mem) j
  have h := robust_pattern W b' π ok (fun i => b i (c i)) (fun v => a (p v))
    (T.map a.toEmbedding) R room
  rw [card_map] at h
  apply h.trans
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_right
  apply card_le_card_of_injOn a.symm _ a.symm.injective.injOn
  intro y hy
  refine mem_filter.mpr ⟨mem_univ _,fun v => ?_⟩
  obtain ⟨out,notmem⟩ := mem_sdiff.mp ((mem_filter.mp hy).2 v)
  let x := a.symm y+p v
  have chart : a x=y+a (p v) := by simp [x]
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩,?_⟩
  · have dist := (mem_filter.mp out).2 i
    rw [←chart] at dist
    simpa [b',x] using dist
  · intro hit
    exact notmem (mem_map.mpr ⟨x,hit,chart⟩)
end Green53AlignedBallPatterns

#print axioms Green53AlignedBallPatterns.reference_outside
#print axioms Green53AlignedBallPatterns.reference_count
