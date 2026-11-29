import Green51RadialGaussianWindow
import Green51RadialOddRank

/-! # A linear near-half codimension bound for permutation-invariant inputs -/

open scoped Pointwise

namespace Green51SymmetricLayers

open Finset Filter Real Green53ParityThreshold
open scoped Pointwise Topology Classical

theorem cube_density {n : ℕ} (A : Finset (𝔽₂ n)) :
    (A.dens : ℝ) = (A.card:ℝ)/(2:ℝ)^n := by
  rw [nnratCast_dens]
  simp [𝔽₂,𝔽,Fintype.card_pi]

theorem threshold_transfer {m b v : ℕ} {c : ℝ} (mp : 0 < m) (pos : 0 ≤ c)
    (cut : (v:ℝ)/(2:ℝ)^(2*m) < 1/2-c/sqrt (2*(m:ℝ))) (A : Finset (𝔽₂ (2*m+b)))
    (dense : 1/2-c/sqrt (2*m+b:ℕ) < (A.dens:ℝ)) : 2^b*v < A.card := by
  have rpos : 0 < sqrt (2*(m:ℝ)) := by positivity
  have cmp : sqrt (2*(m:ℝ)) ≤ sqrt (2*m+b:ℕ) := Real.sqrt_le_sqrt (by push_cast; linarith)
  have le := div_le_div_of_nonneg_left pos rpos cmp
  rw [cube_density,pow_add] at dense
  have less : (v:ℝ)/(2:ℝ)^(2*m) < (A.card:ℝ)/((2:ℝ)^(2*m)*2^b) := by linarith
  have cc := (div_lt_div_iff₀ (by positivity) (by positivity)).mp less
  have positive : (0:ℝ) < (2:ℝ)^(2*m) := by positivity
  have bound : (2:ℝ)^b * v < (A.card:ℝ) := by
    apply lt_of_mul_lt_mul_right (a:=(2:ℝ)^(2*m))
    · linarith only [cc]
    · exact positive.le
  exact_mod_cast bound

theorem fixed_offset_rank (h : ℕ) (hp : 0 < h) {c : ℝ} (pos : 0 ≤ c)
    (cut : c < (2*(h:ℝ)+1)/sqrt (2*π)) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Finset (𝔽₂ n), PermutationInvariant A →
      1/2-c/sqrt (n:ℝ) < (A.dens:ℝ) →
      n ≤ maxCosetDim F (𝔽₂ n) (↑(A+A) : Set (𝔽₂ n)) + (2*h+1) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (volume_below h cut)
  filter_upwards [eventually_ge_atTop (2*(N+3*h+2))] with n hn
  let m := n/2
  have far : N+3*h+2 ≤ m := by dsimp [m]; omega
  have mp : 0 < m := by omega
  have nShape : n = 2*m ∨ n = 2*m+1 := by dsimp [m]; omega
  have row : evenCapacity (2*m) (m-h) = ballSum (2*m) (m-h) := by
    rw [evenCapacity,show 2*m+1-3*(m-h)=0 by omega]
    simp [ballSum,totalWeight]
  have v := hN m (by omega)
  rcases nShape with eq|eq
  · rw [eq]
    intro A inv dense
    have b := threshold_transfer (b:=0) mp pos v A (by simpa using dense)
    simp only [pow_zero,one_mul] at b
    rw [← row] at b
    have rank := even_symmetric_rank (show m-h < m by omega) inv b
    omega
  · rw [eq]
    intro A inv dense
    have b := threshold_transfer (b:=1) mp pos v A dense
    simp only [pow_one] at b
    rw [← row] at b
    have rank := odd_symmetric_rank (show m-h ≤ m by omega) inv b
    omega

end Green51SymmetricLayers

#print axioms Green51SymmetricLayers.cube_density
#print axioms Green51SymmetricLayers.threshold_transfer
#print axioms Green51SymmetricLayers.fixed_offset_rank
