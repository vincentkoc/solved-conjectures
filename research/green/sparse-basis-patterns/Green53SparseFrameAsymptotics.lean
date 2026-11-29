import Green53BoundedFramePatterns
import Green53AlignedScaleWindows

/-! # Positive translate fractions at square-root slack for sparse bases -/

open scoped Pointwise

namespace Green53SparseFrameReadings
open Finset Green53AlignedGaussianWindows Green53AlignedBallPatterns
open scoped Classical Pointwise
variable {J I P : Type*} [Fintype J] [Fintype I] [Fintype P] {m : ℕ}

def scaled_bound (m D n A : ℕ) := D*(m*(2*D)+(n.sqrt+1)/A)
def scaled_cost (m D A : ℕ) :=
  let q := m*(2*D)
  4*2^(2^q)*(4*(q+1)*A+1)^q

theorem scaled_fraction (col : J → ℕ) (a : (J → F) → Fin m → J → ℤ) (D A : ℕ)
    (pos : 0 < A) (bounded : ∀ x i j, -(D:ℤ) ≤ a x i j ∧ a x i j ≤ D) :
    layer_fraction col a (scaled_bound m D (Fintype.card J) A) (scaled_cost m D A) := by
  classical
  intro k x
  let n := Fintype.card J
  let q := m*(2*D)
  let T := cutoff q n
  let w := (n.sqrt+1)/A+1
  have lim := cutoff_large q n
  have span : Fintype.card (layer col k) ≤ n := by rw [Fintype.card_coe]; exact card_le_univ _
  have arr := transfer_box (fun i (j : layer col k) => a x i j.val) D (q+(n.sqrt+1)/A)
    (scaled_cost m D A) (fun i j => bounded x i j.val) (by
      intro c
      have h := paired_balance c T w lim.1 (Nat.zero_lt_succ _)
        ((Nat.mul_le_mul_left (2*q) span).trans lim.2)
      apply h.trans
      apply Nat.mul_le_mul (scaled_cost_bound q n A pos)
      simp [w,q])
  rw [Fintype.card_coe] at arr
  apply arr.trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro u hu
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2⟩

/-- Any fixed multiple of square-root slack gives a dimension-independent fraction
when the incidence and width of a fixed number of basis readings are bounded. -/
theorem square_root_patterns (b : I → (J → F) ≃ₗ[F] (J → F)) (B D A : ℕ) (pos : 0<A)
    (width : ∀ e, (frameSupport b e).card ≤ B) (degree : ∀ j, (incidents (frameSupport b) j).card ≤ D)
    (c : I → J → F) (p : P → J → F) (T : Finset (J → F)) (R : ℕ)
    (room : 2*R+(D*B+1)*scaled_bound (Fintype.card (I×P)) D (Fintype.card J) A < Fintype.card J) :
    2^Fintype.card J ≤ scaled_cost (Fintype.card (I×P)) D A^(D*B+1)*
      ((univ.filter (fun x : J → F => ∀ u, x+p u∈outside b c R \ T)).card+Fintype.card P*T.card) := by
  obtain ⟨col,v,small,orientation,load⟩ := orient_supports (frameSupport b)
    (fun e => row_nonempty (b e.1) e.2) B D width degree
  exact pattern_count b col v orientation _ _ _ small c p T R
    (scaled_fraction col _ D A pos (coeff_bounded _ v _ D (frame_load b c p v D load))) room
end Green53SparseFrameReadings

#print axioms Green53SparseFrameReadings.scaled_bound
#print axioms Green53SparseFrameReadings.scaled_cost
#print axioms Green53SparseFrameReadings.scaled_fraction
#print axioms Green53SparseFrameReadings.square_root_patterns
