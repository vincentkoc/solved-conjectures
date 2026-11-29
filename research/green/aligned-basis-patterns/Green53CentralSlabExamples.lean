import Green53IndependentBlockCaps
import Green53AlignedWindowCounts

/-! # Explicit lists attaining the central-slab power -/

open scoped Pointwise

namespace Green53AlignedGaussianWindows
open Finset Green53Threshold
open Green53AlignedBallPatterns (slab)
open scoped Classical

theorem separate_blocks (r n L : ℕ) :
    (slab (fun i : Fin (r+1) => @stepCentre r n i) L).card ≤ ((L+1)*n.choose (n/2))^(r+1) := by
  classical
  let pack (x : Fin (r+1) × Fin n → F) (j : Fin (r+1)) (k : Fin n) := x (j,k)
  have inj : Function.Injective pack := by
    intro x y h
    funext jk
    exact congrFun (congrFun h jk.1) jk.2
  have cap : (slab (fun i : Fin (r+1) => @stepCentre r n i) L).card ≤
      (Fintype.piFinset fun _j : Fin (r+1) => middleBits n L).card := by
    apply card_le_card_of_injOn pack _ inj.injOn
    intro x hx
    exact Fintype.mem_piFinset.mpr (block_caps L hx)
  simp only [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin] at cap
  exact cap.trans (Nat.pow_le_pow_left (middle_count n L) _)

/-- For block length twice a square, the reciprocal central density grows at
least as the square root of the block length to the power of the row count. -/
theorem sharp_profile (r u L : ℕ) :
    u^(r+1)*(slab (fun i : Fin (r+1) => @stepCentre r (2*u^2) i) L).card ≤
      (L+1)^(r+1)*2^((r+1)*(2*u^2)) := by
  have sep := separate_blocks r (2*u^2) L
  have half : 2*u^2/2=u^2 := by omega
  rw [half] at sep
  have upper := central_layer_bound u
  calc
    _ ≤ u^(r+1)*((L+1)*(2*u^2).choose (u^2))^(r+1) := Nat.mul_le_mul_left _ sep
    _ = (L+1)^(r+1)*(u*(u^2).centralBinom)^(r+1) := by rw [Nat.centralBinom_eq_two_mul_choose,mul_pow,mul_pow]; ring
    _ ≤ (L+1)^(r+1)*(2^(2*u^2))^(r+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left upper.le _)
    _ = _ := by rw [←pow_mul,Nat.mul_comm (2*u^2)]

theorem fixed_width_lower {J : Type*} [Fintype J] {m : ℕ} (c : Fin m → J → F) :
    2^Fintype.card J ≤ 4*2^(2^m)*(4*(m+1)+1)^m*(Nat.sqrt (Fintype.card J)+1)^m*
      (slab c m).card := by
  have ct := cutoff_large m (Fintype.card J)
  have h := paired_balance c _ 1 ct.1 Nat.zero_lt_one ct.2
  simp only [Nat.sub_self,Nat.add_zero] at h
  exact h.trans (Nat.mul_le_mul_right _ (central_cost_bound _ _))
end Green53AlignedGaussianWindows

#print axioms Green53AlignedGaussianWindows.separate_blocks
#print axioms Green53AlignedGaussianWindows.sharp_profile
#print axioms Green53AlignedGaussianWindows.fixed_width_lower
