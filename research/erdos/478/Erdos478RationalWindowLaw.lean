import Erdos478NaturalStartHeights
import Erdos478AnchoredWindowInjectivity
import Erdos478QuadraticStartHeight

/-! # Exact local images at rational anchors on a density-one set of primes -/
namespace Erdos478.RationalStarts
open Finset Real Filter Topology PrimeSpacing
open scoped Classical
noncomputable section

def FullAnchorImages (c : ℝ) (p : ℕ) : Prop :=
  ∀ s H : ℕ, 1≤s → s+H<p → ∀ (a : ℤ) (b : ℕ), 0<b → (a:ZMod p)=(b:ZMod p)*s →
    (((a.natAbs+1+b*H)*b*H^2:ℕ):ℝ)*(log p)^c≤p →
      ((Icc s (s+H)).image (fun i => i.factorial%p)).card=H+1

theorem full_anchor_images {p : ℕ} (hp : p.Prime) {c : ℝ} (large : LargeHeights c p) :
    FullAnchorImages c p := by
  intro s H hs top a b hb lift cost
  have pos := rpow_pos_of_pos (log_pos (Nat.one_lt_cast.mpr hp.one_lt)) c
  exact anchored_image hp ((heights_iff hp c).mp large) a hb lift hs top (Nat.le_floor ((le_div_iff₀ pos).mpr cost))

/-- Every qualifying anchor and length has its whole positive-domain image at once. -/
theorem full_anchor_density {c : ℝ} (hc : 3<c) :
    Tendsto (fun X => primeFraction X (FullAnchorImages c)) atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (large_height_density hc) tendsto_const_nhds
  · apply Eventually.of_forall
    intro X
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro p hp
    obtain ⟨inside,large⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨inside,full_anchor_images (Nat.mem_primesLE.mp inside).2 large⟩
  · filter_upwards [Nat.tendsto_primeCounting.eventually_gt_atTop 0] with X hx
    rw [primeFraction,div_le_iff₀ (Nat.cast_pos.mpr hx),one_mul]
    exact_mod_cast (card_filter_le ..).trans_eq (Nat.primesLE_card_eq_primeCounting X)

/-- The first H+1 positive factorials are pairwise distinct at this cutoff. -/
theorem prefix_image {p H : ℕ} (hp : p.Prime) {c : ℝ} (full : FullAnchorImages c p)
    (hH : 0<H) (top : 1+H<p) (size : (3*(H:ℝ)^3)*(log p)^c≤p) :
    ((Icc 1 (1+H)).image (fun i => i.factorial%p)).card=H+1 := by
  apply full 1 H (by decide) top (1:ℤ) 1 (by decide) (by simp)
  have h : (1:ℝ)≤H := by exact_mod_cast hH
  have l := rpow_nonneg (log_nonneg (Nat.one_le_cast.mpr hp.one_le)) c
  apply le_trans _ size
  apply mul_le_mul_of_nonneg_right _ l
  push_cast
  norm_num
  nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (H:ℝ))]

/-- A two-sided bound for the height of any shortest square lift. -/
theorem square_height_barriers {p i k : ℕ} (hp : p.Prime) {c : ℝ} (large : LargeHeights c p)
    (hit : Collision p i k) :
    (∀ (a : ℤ) (b : ℕ), 0<b → (a:ZMod p)=(b:ZMod p)*i →
      let M := max a.natAbs b
      (p:ℝ)<(((M+1)*M*k^2:ℕ):ℝ)*(log p)^c) ∧
    ∃ b : ℕ, 0<b ∧ ∃ a : ℤ, (a:ZMod p)=(b:ZMod p)*i ∧ max a.natAbs b≤p.sqrt := by
  refine ⟨?_,square_lift p i hp.pos⟩
  intro a b hb lift
  apply (large i k hit (collision_two_le hp hit) a b hb lift).trans_le
  apply mul_le_mul_of_nonneg_right _ (rpow_nonneg (log_nonneg (Nat.one_le_cast.mpr hp.one_le)) c)
  exact_mod_cast Nat.mul_le_mul_right (k^2) (Nat.mul_le_mul (Nat.add_le_add_right (le_max_left a.natAbs b) 1)
    (le_max_right a.natAbs b))

#print axioms FullAnchorImages
#print axioms full_anchor_images
#print axioms full_anchor_density
#print axioms prefix_image
#print axioms square_height_barriers
end
end Erdos478.RationalStarts
