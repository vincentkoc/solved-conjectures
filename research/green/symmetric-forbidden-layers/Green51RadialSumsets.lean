import Green51RadialCriticalDensity
import Green51OddDirectionCapacity

/-! # Coordinate-symmetric inputs in Green's near-half sumset problem -/

open scoped Pointwise

namespace Green51SymmetricLayers

open Finset Filter Real Green53ParityThreshold
open scoped Pointwise Classical Topology

noncomputable def guaranteedRank (n : ℕ) (α : ℝ) : ℕ :=
  sInf {u : ℕ | ∃ A : Finset (𝔽₂ n), PermutationInvariant A ∧ α ≤ (A.dens:ℝ) ∧
    maxCosetDim F (𝔽₂ n) (↑(A+A) : Set (𝔽₂ n)) = u}

theorem between_windows (h : ℕ) (hp : 0 < h) {c : ℝ} (pos : 0 ≤ c)
    (cut : c < (2*(h:ℝ)+1)/sqrt (2*π)) :
    ∀ᶠ n : ℕ in atTop, ∀ α : ℝ, α > 1/2-c/sqrt (n:ℝ) → α ≤ 1 →
      n ≤ guaranteedRank n α + (2*h+1) := by
  filter_upwards [fixed_offset_rank h hp pos cut] with n rank α density upper
  let S : Set ℕ := {u | ∃ A : Finset (𝔽₂ n), PermutationInvariant A ∧ α ≤ (A.dens:ℝ) ∧
    maxCosetDim F (𝔽₂ n) (↑(A+A) : Set (𝔽₂ n)) = u}
  have full : PermutationInvariant (univ : Finset (𝔽₂ n)) := by intro σ x; simp
  have non : S.Nonempty := ⟨_,univ,full,by simpa using upper,rfl⟩
  obtain ⟨A,inv,large,eq⟩ := Nat.sInf_mem non
  have ans := rank A inv (density.trans_le large)
  change _ = guaranteedRank n α at eq
  simpa only [eq] using ans

theorem one_half_linear {c : ℝ} (pos : 0 < c) :
    ∃ b : ℕ, (b:ℝ) ≤ c*sqrt (2*π)+3 ∧
      ∀ᶠ n : ℕ in atTop, ∀ α : ℝ, α > 1/2-c/sqrt (n:ℝ) → α ≤ 1 →
        n ≤ guaranteedRank n α+b := by
  let x := c*sqrt (2*π)/2
  let h := ⌊x⌋₊+1
  have nn : 0 ≤ x := by dsimp [x]; positivity
  have lower := Nat.floor_le nn
  have upper := Nat.lt_floor_add_one x
  have spi : 0 < sqrt (2*π) := by positivity
  have hp : 0 < h := by dsimp [h]; omega
  have cut : c < (2*(h:ℝ)+1)/sqrt (2*π) := by
    rw [lt_div_iff₀ spi]
    dsimp [h]
    push_cast
    dsimp [x] at upper
    linarith
  refine ⟨2*h+1,?_,between_windows h hp pos.le cut⟩
  dsimp [h]
  push_cast
  dsimp [x] at lower
  linarith

end Green51SymmetricLayers

#print axioms Green51SymmetricLayers.guaranteedRank
#print axioms Green51SymmetricLayers.between_windows
#print axioms Green51SymmetricLayers.one_half_linear
