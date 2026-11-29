import Green51HammingCenterMass
import Green51HammingBallCosets

/-! # Density and coset dimension with one free coordinate -/

open Finset Green53ParityThreshold
open scoped Classical Pointwise
namespace Green51HammingCapacity

/-- One free binary coordinate preserves the density. -/
def cylinder {n : ℕ} (A : Finset (𝔽₂ n)) : Finset (𝔽₂ (n + 1)) :=
  univ.filter fun x => Fin.tail x ∈ A

theorem cylinder_card {n : ℕ} (A : Finset (𝔽₂ n)) : (cylinder A).card = 2 * A.card := by
  have slice (b : F) : Green50Downsets.slice (cylinder A) b = A := by
    ext x
    simp [Green50Downsets.slice, cylinder]
  rw [← Green50Downsets.slice_card, slice, slice, two_mul]

theorem cylinder_density {n : ℕ} (A : Finset (𝔽₂ n)) :
    ((cylinder A).dens : ℝ) = (A.dens : ℝ) := by
  rw [nnratCast_dens, nnratCast_dens, cylinder_card]
  simp [𝔽₂, 𝔽, Fintype.card_pi, pow_succ]
  <;> ring

theorem cylinder_double {n r : ℕ} :
    cylinder (Green50Sharp.ball n r) + cylinder (Green50Sharp.ball n r) ⊆
      Green50Sharp.ball (n + 1) (2 * r + 1) := by
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
  have mem : Fin.tail x + Fin.tail y ∈ Green50Sharp.ball n (2 * r) := by
    rw [← Green51TopLayers.ball_double]
    exact add_mem_add (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have weight := (mem_filter.mp mem).2
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  have add : Fin.tail (x + y)=Fin.tail x + Fin.tail y := rfl
  have cons (b : F) (v : 𝔽₂ n) :
      (Green50Sharp.supp (Fin.cons b v)).card = (if b=0 then 0 else 1) + (Green50Sharp.supp v).card := by
    simp [Green50Sharp.supp, card_filter, Fin.sum_univ_succ]
  rw [← Fin.cons_self_tail (x + y), cons, add]
  split <;> omega

/-- Any concrete dense family gives the corresponding upper bound on Green's guarantee. -/
theorem guarantee_of_witness {n : ℕ} (A : Finset (𝔽₂ n)) {α : ℝ} (large : α ≤ (A.dens:ℝ)) :
    Green51.guaranteedMaxCosetDim n α ≤ maxCosetDim F (𝔽₂ n) (↑(A + A) : Set (𝔽₂ n)) :=
  csInf_le (OrderBot.bddBelow _)
    (show maxCosetDim F (𝔽₂ n) (↑(A + A) : Set (𝔽₂ n)) ∈
      {maxCosetDim F (𝔽₂ n) (↑(T + T) : Set (𝔽₂ n)) | (T : Finset (𝔽₂ n)) (_ : T.dens ≥ α)}
      from ⟨A, large, rfl⟩)

/-- A ball or its one-coordinate cylinder works with the same upper density cut. -/
theorem two_ranks {m n r d : ℕ} (shape : m=2 * r + d + 1) (low : m ≤ n) (high : n≤ m + 1)
    (hd : 2 ≤ d) {α : ℝ} (cut : α≤1 / 2 - (d:ℝ) * central (m + 1)) :
    Green51.guaranteedMaxCosetDim n α ≤ n - d - 1 := by
  let A := Green50Sharp.ball m r
  have large : α ≤ (A.dens:ℝ) := cut.trans (ball_mass shape hd)
  rcases (show n=m ∨ n=m + 1 by omega) with e|e <;> subst n
  · have test := guarantee_of_witness A large
    rw [show A + A = Green50Sharp.ball m (2 * r) from Green51TopLayers.ball_double m r,
      Green51TopLayers.ball_dimension] at test
    omega
  · have test := guarantee_of_witness (cylinder A) (α:=α) (by rwa [cylinder_density])
    have mono := maxCosetDim_mono F (𝔽₂ (m + 1)) (Finset.coe_subset.mpr (cylinder_double (n:=m) (r:=r)))
    rw [Green51TopLayers.ball_dimension] at mono
    exact (test.trans mono).trans (by omega)

end Green51HammingCapacity

#print axioms Green51HammingCapacity.cylinder
#print axioms Green51HammingCapacity.cylinder_card
#print axioms Green51HammingCapacity.cylinder_density
#print axioms Green51HammingCapacity.cylinder_double
#print axioms Green51HammingCapacity.guarantee_of_witness
#print axioms Green51HammingCapacity.two_ranks
