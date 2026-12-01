import Green51JointCubicMatrixRates
import Green51CubicMatrixErrorEnvelope
import Green51OddCubicCriticalCutoff

/-! # finite cover probabilities at every signed offset -/

open scoped Pointwise

open Module Green51FibreBalance Green51PowerOrbitOptima Green51EvenRelationCovers Green51ConditionalPlaneRanks
open scoped Classical

namespace Green51CubicMatrixProfile

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

theorem small_odd {m k : ℕ} (hm : 2 ≤ m) (dim : finrank F K=m)
    (odd : Odd m) (small : k < m) (z : Fin (m+k) → K) (e : ℕ)
    (full : ∀ s : K,s≠0 ↔ s∈orbit K (2^(e+m)-3)) :
    |coverProbability z e-0| ≤ (1/2:ℝ)^k := by
  have card : Fintype.card K=2^m := by rw [Module.card_eq_pow_finrank (K := F),ZMod.card,dim]
  have raw := Green51CriticalCubicParity.odd_bound hm dim odd z e
    (show Fintype.card (Fin (m+k)) < 2*m by simp;omega) full
  simp only [Fintype.card_fin] at raw
  have h := (Rat.cast_le (K := ℝ)).mpr raw
  push_cast at h
  rw [sub_zero,abs_of_nonneg (show 0 ≤ coverProbability z e by unfold coverProbability;positivity)]
  change coverProbability z e ≤ ((Fintype.card K:ℝ)-1)*(1/2:ℝ)^(m+k) at h
  refine h.trans ?_
  rw [card,Nat.cast_pow,Nat.cast_ofNat]
  calc
    _ ≤ (2:ℝ)^m*(1/2:ℝ)^(m+k) :=
      mul_le_mul_of_nonneg_right (sub_le_self _ (by norm_num)) (by positivity)
    _ = _ := by rw [pow_add,←mul_assoc,←mul_pow];norm_num

theorem window_errors {d h j : ℕ} (hj : 3 ≤ j) (dim : finrank F K=d+j)
    (z : Fin (d+j+(h+j)) → K) (e : ℕ)
    (full : ∀ s : K,s≠0 ↔ s∈orbit K (2^(e+(d+j))-3)) :
    (Even (d+j) → |coverProbability z e-missed (d+j) (h+j)| ≤ fieldError d h j) ∧
    (Odd (d+j) → h < d → |coverProbability z e-0| ≤ (1/2:ℝ)^(h+j)) ∧
    (Odd (d+j) → d ≤ h → |coverProbability z e-finiteProduct (h-d) (d+j)| ≤ fieldError d h j) := by
  have card : Fintype.card K=2^(d+j) := by rw [Module.card_eq_pow_finrank (K := F),ZMod.card,dim]
  have size : 6 ≤ Fintype.card K := by
    rw [card]
    exact le_trans (by decide : 6 ≤ 2^3) (Nat.pow_le_pow_right (by decide) (by omega))
  have hm : 2 ≤ d+j := by omega
  constructor
  · intro ev
    have a := even_profile hm dim ev z e (⟨0,by omega⟩ : Fin (d+j+(h+j))) size full
    simpa only [Fintype.card_fin,Nat.add_sub_cancel_left,card,Nat.cast_pow,Nat.cast_ofNat,fieldError] using a
  constructor
  · intro odd lower
    exact small_odd hm dim odd (by omega) z e full
  · intro odd higher
    have a := odd_profile hm dim odd z e (h-d)
      (show Fintype.card (Fin (d+j+(h+j)))=2*(d+j)+(h-d) by rw [Fintype.card_fin];omega) size full
    simpa only [Fintype.card_fin,card,Nat.cast_pow,Nat.cast_ofNat,fieldError] using a

end Green51CubicMatrixProfile

#print axioms Green51CubicMatrixProfile.small_odd
#print axioms Green51CubicMatrixProfile.window_errors
