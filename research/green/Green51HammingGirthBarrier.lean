import Green51MonotoneGirthThreshold
import Green51HammingBallCosets
import Green51DensityRankTransfer

/-! # The slope obstruction for rank bounds in Green's sumset problem -/

open Finset Green53ParityThreshold
open scoped Classical Pointwise
namespace Green51TopLayers

/-- Any universal two-coordinate bound must respect the obstruction in every odd dimension `4t + 3`. -/
theorem rank_barrier {a B m : ℕ} (law : Green51RankDensity.RankBound a B m) (t : ℕ) :
    m * (2 * t + 3) ≤ a * (4 * t + 3) + B := by
  by_contra! small
  let D := topLayers (4 * t + 3) 2
  obtain ⟨f, avoids⟩ := law (4 * t + 3) (2 * t + 3) (by omega) small D (by
    intro R sub o z
    have bound := odd_rank_bound R sub o z
    obtain ⟨b, hb⟩ := o
    omega)
  obtain ⟨x, hx, zero⟩ := two_kernel f
  exact avoids x hx zero

/-- The limiting slope of a rank and odd-girth bound for four colours is at most two. -/
theorem slope_barrier {a B m : ℕ} (law : Green51RankDensity.RankBound a B m) :
    m ≤ 2 * a ∧ (m = 2 * a → 3 * a ≤ B) := by
  constructor
  · by_contra! high
    have test := rank_barrier law (B + 1)
    have gap := Nat.mul_le_mul_right (2 * (B + 1) + 3) (show 2 * a + 1 ≤ m by omega)
    nlinarith
  · intro eq
    have test := rank_barrier law 0
    rw [eq] at test
    omega
/-- Actual Green sumsets attain the rank obstruction at each codimension and odd length. -/
theorem hamming_obstruction (d t : ℕ) (hd : 0 < d) :
    let n := d * (2 * t + 1) + 1
    let A := Green50Sharp.ball n (d * t)
    (A + A)ᶜ = topLayers n d ∧
    maxCosetDim F (𝔽₂ n) (↑(A + A) : Set (𝔽₂ n)) = n - d - 1 ∧
    ∃ C, Green51GirthFrame.ShortestOddCircuit (A + A)ᶜ C ∧ C.card = 2 * t + 3 := by
  dsimp only
  have rank : d * (2 * t + 1) + 1 = 2 * (d * t) + d + 1 := by ring
  rw [missing_ball rank, doubled_dimension]
  exact ⟨rfl, by omega, first_rank d t hd⟩

end Green51TopLayers

#print axioms Green51TopLayers.rank_barrier
#print axioms Green51TopLayers.slope_barrier
#print axioms Green51TopLayers.hamming_obstruction
