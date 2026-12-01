import ButsonSparseOrthogonality

/-! The imaginary support is a permutation or has a quantitative excess over the order. -/

set_option pp.fullNames true

open Finset Matrix
namespace ButsonHadamardMatrix.ImaginarySupport

private theorem heavy_neighbors {n b : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsButsonHadamard 4 M) (hn : n=4*b+2) (big : 2<n)
    (low : imaginaryCount M<2*(n-1)) {i : Fin n} (hi : i∈heavy M) :
    entries M i ⊆ heavy M.conjTranspose := by
  classical
  intro j hj
  apply mem_filter.mpr ⟨mem_univ _,?_⟩
  intro eqn
  obtain ⟨k,hk⟩ := card_eq_one.mp eqn
  have e : i=k := by
    have p := (adjoint_entries M j i).mpr hj
    rwa [hk,mem_singleton] at p
  have singleton := isolated_of_single (adjoint_butson hm (by omega)) hn big ((count_adjoint M) ▸ low) hk
  rw [Matrix.conjTranspose_conjTranspose,←e] at singleton
  exact (mem_filter.mp hi).2 (by rw [singleton,card_singleton])

theorem core_size {n b : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsButsonHadamard 4 M) (hn : n=4*b+2) (big : 2<n)
    (low : imaginaryCount M<2*(n-1)) (nonempty : (heavy M).Nonempty) :
    4≤(heavy M).card := by
  obtain ⟨i,hi⟩ := nonempty
  have hi' := (degree_alternative hm hn big low i).resolve_left (mem_filter.mp hi).2
  obtain ⟨j,hj,k,hk,ne⟩ := one_lt_card.mp (show 1<(entries M i).card by omega)
  have adj := adjoint_butson hm (by omega)
  have low' := (count_adjoint M) ▸ low
  have imp (c : Fin n) (hc : c∈entries M i) : entries M.conjTranspose c ⊆ heavy M ∧
      3≤(entries M.conjTranspose c).card := by
    have mem := heavy_neighbors hm hn big low hi hc
    exact ⟨by simpa only [Matrix.conjTranspose_conjTranspose] using heavy_neighbors adj hn big low' mem,
      (degree_alternative adj hn big low' c).resolve_left (mem_filter.mp mem).2⟩
  by_contra! small
  obtain ⟨sj,dj⟩ := imp j hj
  obtain ⟨sk,dk⟩ := imp k hk
  exact ne (entries_injective adj hn big ((eq_of_subset_of_card_le sj (by omega)).trans
    (eq_of_subset_of_card_le sk (by omega)).symm))

theorem count_eq_order_iff {n b : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsButsonHadamard 4 M) (hn : n=4*b+2) (big : 2<n) :
    imaginaryCount M=n ↔ ∃ f : Equiv.Perm (Fin n), ∀ i, entries M i={f i} := by
  classical
  constructor
  · intro e
    have low : imaginaryCount M<2*(n-1) := by omega
    have bd := heavy_bound hm hn big low
    have none : heavy M=∅ := card_eq_zero.mp (by omega)
    have one (i : Fin n) : (entries M i).card=1 := by
      by_contra ne
      have p : i∈heavy M := mem_filter.mpr ⟨mem_univ _,ne⟩
      simp [none] at p
    choose f hf using fun i => card_eq_one.mp (one i)
    have inj : Function.Injective f := fun i j e => entries_injective hm hn big ((hf i).trans (by rw [e,←hf]))
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),hf⟩
  · rintro ⟨f,hf⟩
    simp [imaginaryCount,hf]

/-- Globally, the number of imaginary entries either equals the order or is at least
min(n+8,2(n−1)). In particular seven consecutive counts above n are impossible for n≥10. -/
theorem imaginary_gap {n b : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsButsonHadamard 4 M) (hn : n=4*b+2) (big : 2<n) :
    imaginaryCount M=n ∨ min (n+8) (2*(n-1)) ≤ imaginaryCount M := by
  by_cases low : imaginaryCount M<2*(n-1)
  · by_cases ne : (heavy M).Nonempty
    · have bd := heavy_bound hm hn big low
      have sz := core_size hm hn big low ne
      exact Or.inr ((min_le_left _ _).trans (by omega))
    · have one (i : Fin n) : (entries M i).card=1 := by
        by_contra h
        exact ne ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
      left
      simp [imaginaryCount,one]
  · exact Or.inr ((min_le_right _ _).trans (le_of_not_gt low))

end ButsonHadamardMatrix.ImaginarySupport

#print axioms ButsonHadamardMatrix.ImaginarySupport.count_eq_order_iff
#print axioms ButsonHadamardMatrix.ImaginarySupport.imaginary_gap
