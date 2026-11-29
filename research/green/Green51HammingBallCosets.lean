import Green51UpperLayerDirections
import Green50HammingDensity

/-! # Exact coset dimensions of Hamming ball doubles -/

open Finset Green53ParityThreshold
open scoped Classical Pointwise
namespace Green51TopLayers

/-- The support and zero positions partition the coordinates. -/
theorem supp_eq_compl {n : ℕ} (x : 𝔽₂ n) : Green50Sharp.supp x = (zeros x)ᶜ := by
  ext i
  simp [Green50Sharp.supp, zeros]

/-- Hamming balls double exactly up to twice their radius, in every dimension. -/
theorem ball_double (n r : ℕ) :
    Green50Sharp.ball n r + Green50Sharp.ball n r = Green50Sharp.ball n (2 * r) := by
  classical
  ext x
  constructor
  · intro hx
    apply mem_filter.mpr
    exact ⟨mem_univ _, Green50Sharp.weight_of_mem_sum (r:=2) (by simpa [two_nsmul] using hx)⟩
  · intro hx
    let S := Green50Sharp.supp x
    have small : S.card ≤ 2 * r := (mem_filter.mp hx).2
    obtain ⟨T, sub, size⟩ := exists_subset_card_eq (s:=S) (min_le_right r S.card)
    let a := off Tᶜ
    let b := off (S \ T)ᶜ
    have sa : Green50Sharp.supp a = T := by simp [a, supp_eq_compl]
    have sb : Green50Sharp.supp b = S \ T := by simp [b, supp_eq_compl]
    apply mem_add.mpr
    refine ⟨a, mem_filter.mpr ⟨mem_univ _, by rw [sa, size]; exact min_le_left _ _⟩,
      b, mem_filter.mpr ⟨mem_univ _, by rw [sb, card_sdiff_of_subset sub]; omega⟩, ?_⟩
    funext i
    have hs : i ∈ S ↔ x i ≠ 0 := by simp [S, Green50Sharp.supp]
    by_cases h : i ∈ T
    · have nz := hs.mp (sub h)
      have one := ((show ∀ b : F, b=0 ∨ b=1 from by decide) (x i)).resolve_left nz
      simp [Pi.add_apply, a, b, off, h, one]
    · by_cases h' : i ∈ S
      · have one := ((show ∀ b : F, b=0 ∨ b=1 from by decide) (x i)).resolve_left (hs.mp h')
        simp [Pi.add_apply, a, b, off, h, h', one]
      · have zero : x i = 0 := by simpa using (fun nz => h' (hs.mpr nz))
        simp [Pi.add_apply, a, b, off, h, h', zero]

/-- At matching parity the upper layers are the actual missing directions of one Hamming ball. -/
theorem missing_ball {n r d : ℕ} (rank : n = 2 * r + d + 1) :
    (Green50Sharp.ball n r + Green50Sharp.ball n r)ᶜ = topLayers n d := by
  rw [ball_double]
  ext x
  simp only [mem_compl, Green50Sharp.ball, topLayers, mem_filter, mem_univ, true_and,
    supp_eq_compl, card_compl, Fintype.card_fin]
  have h : (zeros x).card ≤ n := by simpa using (card_le_univ (zeros x))
  omega

/-- The set of vectors of weight at most `w` has largest coset dimension exactly `min n w`. -/
theorem ball_dimension (n w : ℕ) :
    maxCosetDim F (𝔽₂ n) (Green50Sharp.ball n w : Set (𝔽₂ n)) = min n w := by
  classical
  let A := Green50Sharp.ball n w
  have cap (S : AffineSubspace F (𝔽₂ n)) (sub : (S : Set (𝔽₂ n)) ⊆ A) :
      Module.finrank F S.direction ≤ w := by
    by_cases emp : S = ⊥
    · rw [emp, AffineSubspace.direction_bot]; simp
    obtain ⟨v, hv⟩ := (AffineSubspace.nonempty_iff_ne_bot S).mpr emp
    obtain ⟨y, hy, le⟩ := Green50Sharp.max_weight S.direction v
    have mem : y ∈ S := by
      obtain ⟨z, hz, rfl⟩ := hy
      simpa [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction hz hv
    exact le.trans (mem_filter.mp (sub mem)).2
  have rank (S : AffineSubspace F (𝔽₂ n)) : Module.finrank F S.direction ≤ n := by
    simpa using Submodule.finrank_le S.direction
  apply le_antisymm
  · refine csSup_le ⟨0, ⊥, by simp, by simp⟩ ?_
    rintro _ ⟨S, sub, rfl⟩
    exact le_min (rank S) (cap S sub)
  · obtain ⟨T, _, size⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n)))
      (by simpa using min_le_left n w : min n w ≤ (univ : Finset (Fin n)).card)
    let L : 𝔽₂ n →ₗ[F] (↥(Tᶜ : Finset (Fin n)) → F) := LinearMap.pi fun i => LinearMap.proj i.val
    have eq := L.finrank_range_add_finrank_ker
    have le := Submodule.finrank_le (LinearMap.range L)
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_fin, card_compl] at eq le
    have bound : min n w ≤ Module.finrank F L.ker := by omega
    apply bound.trans
    apply le_csSup
    · exact ⟨n, by rintro _ ⟨S, _, rfl⟩; exact rank S⟩
    refine ⟨L.ker.toAffineSubspace, ?_, by rw [Submodule.toAffineSubspace_direction]⟩
    intro x hx
    apply mem_filter.mpr
    refine ⟨mem_univ _, (card_le_card (t:=T) ?_).trans (size ▸ min_le_right n w)⟩
    intro i hi
    by_contra no
    exact (mem_filter.mp hi).2 (congrFun (LinearMap.mem_ker.mp hx) (⟨i, mem_compl.mpr no⟩ : ↥(Tᶜ : Finset (Fin n))))

theorem doubled_dimension (n r : ℕ) :
    maxCosetDim F (𝔽₂ n) (↑(Green50Sharp.ball n r + Green50Sharp.ball n r) : Set (𝔽₂ n)) =
      min n (2 * r) := by rw [ball_double, ball_dimension]

/-- The exact cardinality of the witness gives a finite upper bound for the pinned Green 51 function. -/
theorem guaranteed_ball (n r : ℕ) {α : ℝ}
    (density : α ≤ ((∑ i ∈ range (r + 1), n.choose i : ℕ) : ℝ) / 2^n) :
    Green51.guaranteedMaxCosetDim n α ≤ min n (2 * r) := by
  let A := Green50Sharp.ball n r
  have large : α ≤ (A.dens : ℝ) := by
    rw [nnratCast_dens]
    simpa [A, Green50Downsets.Cube, Green50HammingDensity.ball_count,
      Fintype.card_pi] using density
  rw [← doubled_dimension n r]
  exact csInf_le (OrderBot.bddBelow _)
    (show maxCosetDim F (𝔽₂ n) (↑(A + A) : Set (𝔽₂ n)) ∈
      {maxCosetDim F (𝔽₂ n) (↑(T + T) : Set (𝔽₂ n)) | (T : Finset (𝔽₂ n)) (_ : T.dens ≥ α)}
      from ⟨A, large, rfl⟩)

end Green51TopLayers

#print axioms Green51TopLayers.supp_eq_compl
#print axioms Green51TopLayers.ball_double
#print axioms Green51TopLayers.missing_ball
#print axioms Green51TopLayers.ball_dimension
#print axioms Green51TopLayers.doubled_dimension
#print axioms Green51TopLayers.guaranteed_ball
