import Green86DilationGridCoordinates
import Green86OccupancyTails

/-! Translate aligned-cell occupancy on the common grid to the pinned
circle count, with a loss of a factor of two for arbitrary intervals. -/

namespace Green86DilationIntervalTransfer

open Finset Green86OccupancyBlocks Green86LacunaryGridMoment Green86DilationGridCoordinates
  Green86DilationSlidingCells Green86OccupancyTails

def integers (A : Finset ℕ) : Finset ℤ := A.image Nat.cast

theorem card_integers (A : Finset ℕ) : (integers A).card=A.card :=
  card_image_of_injective _ Nat.cast_injective

theorem count_integers (A : Finset ℕ) (θ t : ℝ) :
    Green86.numInInterval (integers A) θ t =
      (A.filter fun (i : ℕ) => Int.fract (θ*(i:ℝ)-t)<1/(A.card:ℝ)).card := by
  classical
  unfold Green86.numInInterval
  rw [card_integers]
  unfold integers
  rw [filter_image]
  simp [card_image_of_injective _ (Nat.cast_injective (R := ℤ))]

theorem sliding {A : Finset ℕ} (hp : ∀ i∈A, 0 < i) (hne : A.Nonempty) {x : ℕ}
    (hx : x∈grid A) {θ : ℝ}
    (code : ∀ i∈A, cell A.card (θ*i) = (x/width A i:ℕ)) (t : ℝ) (T : ℕ)
    (aligned : ∀ j ∈ range A.card, load (family A j) A x ≤ T) :
    Green86.numInInterval (integers A) θ t ≤ 2*T := by
  classical
  let n := A.card
  have hn : 0 < n := card_pos.mpr hne
  have pos : 0 < (n:ℤ) := by exact_mod_cast hn
  let label (z : ℤ) := (z%n).toNat
  have admiss (z : ℤ) : label z ∈ range n := by
    have lo := Int.emod_nonneg z pos.ne'
    have hi := Int.emod_lt_of_pos z pos
    apply mem_range.mpr
    unfold label; omega
  let h := cell n t
  let bucket (j : ℕ) := A.filter (fun i => hit (family A j i) x)
  have sub : (A.filter fun (i : ℕ) => Int.fract (θ*(i:ℝ)-t)<1/(n:ℝ)) ⊆
      bucket (label h) ∪ bucket (label (h+1)) := by
    intro i hi
    obtain ⟨hA,yes⟩ := mem_filter.mp hi
    have which := two_cells hn yes
    rw [code i hA] at which
    have base := block_hit hp hx i hA
    have choose (z : ℤ) (ec : ((x/width A i:ℕ):ℤ)%n=z%n) :
        i ∈ bucket (label z) := by
      have id : (x/width A i)%n=label z := by
        rw [←Int.natCast_mod] at ec
        exact_mod_cast congrArg Int.toNat ec
      exact mem_filter.mpr ⟨hA,id ▸ base⟩
    exact mem_union.mpr (which.imp (choose h) (choose (h+1)))
  rw [count_integers]
  have upper := (card_le_card sub).trans (card_union_le ..)
  have both := add_le_add (aligned (label h) (admiss h)) (aligned (label (h+1)) (admiss (h+1)))
  exact upper.trans (by simpa only [two_mul,bucket,load] using both)

end Green86DilationIntervalTransfer

#print axioms Green86DilationIntervalTransfer.integers
#print axioms Green86DilationIntervalTransfer.card_integers
#print axioms Green86DilationIntervalTransfer.count_integers
#print axioms Green86DilationIntervalTransfer.sliding
