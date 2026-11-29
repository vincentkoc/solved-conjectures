import Green51CompressedDistances
import Green51DownwardDoubleCapacity

/-! # The sharp VC-dimension bound for binary doubles -/

open Finset Green53ParityThreshold Green51DownwardDiameter
open scoped Classical Pointwise FinsetFamily symmDiff
namespace Green51Shattering


/-- The support bijection on all coordinates, using the active-coordinate decomposition. -/
def coord (n : ℕ) : (Fin n → F) ≃ Finset (Fin n) :=
  (Green51Hyperplane.splitSupport n 0).trans (Equiv.prodUnique _ _)

theorem coord_eq {n : ℕ} (x : Fin n → F) : coord n x = Green50Sharp.supp x := rfl

theorem coord_add {n : ℕ} (x y : Fin n → F) :
    coord n (x+y) = coord n x ∆ coord n y :=
  Green51Hyperplane.support_add (d:=n) (r:=0) x y

/-- The set system of supports in a binary family. -/
def supports {n : ℕ} (A : Finset (Fin n → F)) : Finset (Finset (Fin n)) :=
  A.map (coord n).toEmbedding

theorem supports_add {n : ℕ} (A B : Finset (Fin n → F)) :
    supports (A+B) = sums (supports A) (supports B) := by
  ext s
  constructor
  · intro h
    obtain ⟨z,hz,rfl⟩ := mem_map.mp h
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
    change coord n (x+y) ∈ _
    rw [coord_add]
    exact sum_mem (mem_map.mpr ⟨_,hx,rfl⟩) (mem_map.mpr ⟨_,hy,rfl⟩)
  · intro h
    obtain ⟨⟨s,t⟩,hp,rfl⟩ := mem_image.mp h
    obtain ⟨hs,ht⟩ := mem_product.mp hp
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hs
    obtain ⟨y,hy,rfl⟩ := mem_map.mp ht
    exact mem_map.mpr ⟨x+y,add_mem_add hx hy,coord_add x y⟩

private theorem count_of_diameter {n s : ℕ} (A : Finset (Fin n → F))
    (diam : ∀ x ∈ A, ∀ y ∈ A, hammingDist x y ≤ s) : A.card ≤ capacity n s := by
  by_cases full : n ≤ s
  · rw [capacity, if_pos full]
    simpa [Fintype.card_pi, F] using A.card_le_univ
  by_cases even : s%2=0
  · rw [capacity, if_neg full, if_pos even]
    apply Green51DiametricSpectrum.even_count (by omega)
    intro x hx y hy
    have := diam x hx y hy; omega
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [capacity, if_neg full, if_neg even, Nat.succ_sub_one]
    apply Green51DiametricSpectrum.odd_count (by omega)
    intro x hx y hy
    have := diam x hx y hy; omega

/-- The sharp binary sumset bound of Cambie, Girão and Kang, Theorem 1.2. -/
theorem vc_capacity {n s : ℕ} (A : Finset (Fin n → F))
    (bound : (supports (A+A)).vcDim ≤ s) : A.card ≤ capacity n s := by
  classical
  obtain ⟨B, size, dist⟩ := compressed_distances (supports A)
  let C := B.map (coord n).symm.toEmbedding
  have same : C.card = A.card := by simpa [C,supports] using size
  rw [← same]
  apply count_of_diameter
  intro x hx y hy
  obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
  have lower := (dist u hu v hv).card_le_vcDim
  rw [← supports_add] at lower
  rw [← Green51DownwardDiameter.support_distance, ← coord_eq, coord_add]
  simpa using lower.trans bound

end Green51Shattering

#print axioms Green51Shattering.coord
#print axioms Green51Shattering.coord_eq
#print axioms Green51Shattering.coord_add
#print axioms Green51Shattering.supports
#print axioms Green51Shattering.supports_add
#print axioms Green51Shattering.vc_capacity
