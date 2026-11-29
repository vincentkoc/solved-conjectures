import Green51HammingCylinderDensity

/-! # Largest affine dimension of a downward closed double -/

open Finset Green53ParityThreshold
open scoped Classical Pointwise
namespace Green51DownwardDiameter

/-- Coordinate downward closure turns the support of each member into a full linear subspace. -/
theorem support_le_dimension {n : ℕ} {D : Finset (𝔽₂ n)} (down : Green50Downsets.Downward D)
    {x : 𝔽₂ n} (mem : x ∈ D) :
    (Green50Sharp.supp x).card ≤ maxCosetDim F (𝔽₂ n) (D : Set (𝔽₂ n)) := by
  let T := Green50Sharp.supp x
  let L : 𝔽₂ n →ₗ[F] (↥(Tᶜ : Finset (Fin n)) → F) := LinearMap.pi fun i => LinearMap.proj i.val
  have eq := L.finrank_range_add_finrank_ker
  have le := Submodule.finrank_le (LinearMap.range L)
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_fin, card_compl] at eq le
  have size : T.card ≤ n := by simpa using T.card_le_univ
  have bound : T.card ≤ Module.finrank F L.ker := by omega
  apply bound.trans
  apply le_csSup
  · exact ⟨n, by rintro _ ⟨S, _, rfl⟩; simpa using Submodule.finrank_le S.direction⟩
  refine ⟨L.ker.toAffineSubspace, ?_, by rw [Submodule.toAffineSubspace_direction]⟩
  intro y hy
  apply down _ mem
  intro i nz zero
  have off : i ∉ T := by simp [T, Green50Sharp.supp, zero]
  exact nz (congrFun (LinearMap.mem_ker.mp hy) (⟨i, mem_compl.mpr off⟩ : ↥(Tᶜ : Finset (Fin n))))

theorem support_distance {n : ℕ} (x y : 𝔽₂ n) :
    (Green50Sharp.supp (x + y)).card = hammingDist x y := by
  have bit : ∀ a b : F, (a + b ≠ 0) ↔ a ≠ b := by decide
  simp [Green50Sharp.supp, hammingDist, bit]

/-- For a downward closed double, bounding its largest coset is equivalent to bounding
all the pairwise Hamming distances in the original family. -/
theorem dimension_iff_diameter {n : ℕ} (A : Finset (𝔽₂ n)) (down : Green50Downsets.Downward (A + A))
    (s : ℕ) : maxCosetDim F (𝔽₂ n) (↑(A + A) : Set (𝔽₂ n)) ≤ s ↔
      ∀ x ∈ A, ∀ y ∈ A, hammingDist x y ≤ s := by
  constructor
  · intro dimension x hx y hy
    rw [←support_distance]
    exact (support_le_dimension down (add_mem_add hx hy)).trans dimension
  · intro diam
    have sub : A + A ⊆ Green50Sharp.ball n s := by
      intro z hz
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
      exact mem_filter.mpr ⟨mem_univ _, (support_distance x y).trans_le (diam _ hx _ hy)⟩
    have bound := maxCosetDim_mono F (𝔽₂ n) (Finset.coe_subset.mpr sub)
    rw [Green51TopLayers.ball_dimension] at bound
    exact bound.trans (min_le_right _ _)

/-- Even for the empty family, the maximum distance is exactly the largest affine dimension. -/
theorem dimension_eq_diameter {n : ℕ} (A : Finset (𝔽₂ n)) (down : Green50Downsets.Downward (A + A)) :
    maxCosetDim F (𝔽₂ n) (↑(A + A) : Set (𝔽₂ n)) =
      (A ×ˢ A).sup (fun xy => hammingDist xy.1 xy.2) := by
  apply le_antisymm
  · apply (dimension_iff_diameter A down _).2
    intro x hx y hy
    exact Finset.le_sup (f := fun xy : 𝔽₂ n × 𝔽₂ n => hammingDist xy.1 xy.2)
      (show (x, y) ∈ A ×ˢ A from mem_product.mpr ⟨hx, hy⟩)
  · apply Finset.sup_le
    intro xy hxy
    exact (dimension_iff_diameter A down _).1 le_rfl xy.1 (mem_product.mp hxy).1 xy.2 (mem_product.mp hxy).2

theorem downward_ball (n r : ℕ) : Green50Downsets.Downward (Green50Sharp.ball n r) := by
  intro x hx y sub
  apply mem_filter.mpr
  refine ⟨mem_univ _, (card_le_card (show Green50Sharp.supp y ⊆ Green50Sharp.supp x from ?_)).trans
    (mem_filter.mp hx).2⟩
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _, sub j (mem_filter.mp hj).2⟩

open Green51HammingCapacity in
theorem cylinder_sum {n : ℕ} (A B : Finset (𝔽₂ n)) : cylinder A + cylinder B = cylinder (A + B) := by
  ext z
  constructor
  · intro hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
    exact mem_filter.mpr ⟨mem_univ _, add_mem_add (mem_filter.mp hx).2 (mem_filter.mp hy).2⟩
  · intro hz
    obtain ⟨x, hx, y, hy, sum⟩ := mem_add.mp (mem_filter.mp hz).2
    refine mem_add.mpr ⟨Fin.cons (z 0) x, ?_, Fin.cons 0 y, ?_, ?_⟩
    · simp [cylinder, hx]
    · simp [cylinder, hy]
    · funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp
      · simpa [Fin.tail] using congrFun sum i

open Green51HammingCapacity in
theorem downward_cylinder {n : ℕ} (A : Finset (𝔽₂ n)) (down : Green50Downsets.Downward A) :
    Green50Downsets.Downward (cylinder A) := by
  intro x hx y sub
  exact mem_filter.mpr ⟨mem_univ _, down _ (mem_filter.mp hx).2 _ (fun i => sub i.succ)⟩

end Green51DownwardDiameter

#print axioms Green51DownwardDiameter.support_le_dimension
#print axioms Green51DownwardDiameter.support_distance
#print axioms Green51DownwardDiameter.dimension_iff_diameter
#print axioms Green51DownwardDiameter.dimension_eq_diameter
#print axioms Green51DownwardDiameter.downward_ball
#print axioms Green51DownwardDiameter.cylinder_sum
#print axioms Green51DownwardDiameter.downward_cylinder
