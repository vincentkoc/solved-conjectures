import Green53SparseFrameWeights
import Green53SparseIncidenceOrientation
import Green53AlignedBallPatterns

/-! # Translating finite patterns past balls in sparse coordinate bases -/

open scoped Pointwise

namespace Green53SparseFrameReadings
open Finset Green53AlignedBallPatterns
open scoped Classical Pointwise
variable {I P J : Type*} [Fintype I] [Fintype P] [Fintype J]

theorem pattern_count (b : I → (J → F) ≃ₗ[F] (J → F)) (col : J → ℕ) (v : I × J → J)
    (ord : oriented (frameSupport b) v col) (B C L : ℕ) (range_ok : ∀ j, col j < L)
    (c : I → J → F) (p : P → J → F) (T : Finset (J → F)) (R : ℕ)
    (fraction : layer_fraction col (coeff (frameSupport b) v (frameWeight b c p)) B C)
    (room : 2*R+L*B < Fintype.card J) :
    2^Fintype.card J ≤ C^L*
      ((univ.filter (fun x : J → F => ∀ u, x+p u∈outside b c R \ T)).card+Fintype.card P*T.card) := by
  classical
  let m := Fintype.card (I×P)
  let G := univ.filter fun x:J → F => ∀ r, |(reading (frameSupport b) (frameWeight b c p) x r:ℝ)| ≤ (L:ℝ)*B
  have bound := reading_count (frameSupport b) v col ord (frameWeight b c p) B C L range_ok fraction
  apply bound.trans
  apply Nat.mul_le_mul_left
  apply (damaged_starts G p T).trans
  apply Nat.add_le_add_right
  apply card_le_card
  intro x hx
  obtain ⟨good,avoid⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨mem_univ _,fun u => mem_sdiff.mpr ⟨?_,avoid u⟩⟩
  refine mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩
  have g := (mem_filter.mp good).2 (Fintype.equivFin (I×P) (i,u))
  rw [frame_score] at g
  have le := (abs_le.mp g).2
  have free : 2*(R:ℝ)+(L:ℝ)*(B:ℝ)<(Fintype.card J:ℝ) := by exact_mod_cast room
  have far : (R:ℝ)<(hammingDist (b i (x+p u)) (c i):ℝ) := by linarith only [free,le]
  exact_mod_cast far

theorem oriented_patterns (b : I → (J → F) ≃ₗ[F] (J → F)) (col : J → ℕ) (v : I × J → J)
    (ord : oriented (frameSupport b) v col) (D L : ℕ) (range_ok : ∀ j, col j < L)
    (load : ∀ j, (fiber v j).card ≤ D)
    (c : I → J → F) (p : P → J → F) (T : Finset (J → F)) (R : ℕ)
    (room : 2*R+L*signed_bound (Fintype.card (I×P)) D < Fintype.card J) :
    2^Fintype.card J ≤ signDen (Fintype.card (I×P)) D (Fintype.card J)^L*
      ((univ.filter (fun x : J → F => ∀ u, x+p u∈outside b c R \ T)).card+Fintype.card P*T.card) :=
  pattern_count b col v ord _ _ L range_ok c p T R (fixed_fraction col _ D
    (coeff_bounded _ v _ D (frame_load b c p v D load))) room

/-- Fixed row width and fixed total input degree leave a polynomial fraction of all
pattern translates at any radius a sufficiently large constant below half. -/
theorem bounded_patterns (b : I → (J → F) ≃ₗ[F] (J → F)) (B D : ℕ)
    (width : ∀ e, (frameSupport b e).card ≤ B)
    (degree : ∀ j, (incidents (frameSupport b) j).card ≤ D)
    (c : I → J → F) (p : P → J → F) (T : Finset (J → F)) (R : ℕ)
    (room : 2*R+(D*B+1)*signed_bound (Fintype.card (I×P)) D < Fintype.card J) :
    2^Fintype.card J ≤ signDen (Fintype.card (I×P)) D (Fintype.card J)^(D*B+1)*
      ((univ.filter (fun x : J → F => ∀ u, x+p u∈outside b c R \ T)).card+Fintype.card P*T.card) := by
  obtain ⟨col,v,small,orientation,load⟩ := orient_supports (frameSupport b)
    (fun e => row_nonempty (b e.1) e.2) B D width degree
  exact oriented_patterns b col v orientation D _ small load c p T R room
end Green53SparseFrameReadings

#print axioms Green53SparseFrameReadings.oriented_patterns
#print axioms Green53SparseFrameReadings.bounded_patterns
#print axioms Green53SparseFrameReadings.pattern_count
