import ThetaPrefixCylinderMoment
import ThetaUnsignedPrefixCutoff

/-! Finite branch identities for the classical induced invariant density of the even-CF map. -/
noncomputable section
open Set Finset
namespace Arxiv.«2501.03234».ThetaInducedPrefixDensity
open ThetaPrefixInterlacing ThetaPrefixCellIntegral ThetaUnsignedPrefixCutoff

def rho (x : ℝ) := 2/((1+x)*(3-x))
def remnant (i : ℕ) (x : ℝ) := (1/2)*((2*(i : ℝ)+1+x)⁻¹+(2*(i : ℝ)+3-x)⁻¹)

theorem rho_bounds {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 1/2 ≤ rho x ∧ rho x ≤ 1 := by
  have hd : 0 < (1+x)*(3-x) := mul_pos (by linarith [hx.1]) (by linarith [hx.2])
  unfold rho
  rw [le_div_iff₀ hd,div_le_iff₀ hd]
  constructor <;> nlinarith [sq_nonneg (1-x),mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]

theorem neutral {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : rho x = invariant x - left invariant 0 x := by
  simp only [left,Nat.cast_zero,zero_add,mul_one]
  rw [weight_eq (by linarith [hx.2])]
  unfold rho invariant
  have hx1 : 1-x^2 ≠ 0 := by nlinarith [mul_pos (sub_pos.mpr hx.2) (show 0 < 1+x by linarith [hx.1])]
  field_simp [hx1,show 1+x ≠ 0 by linarith [hx.1],show 3-x ≠ 0 by linarith [hx.2],
    show 2-x-1 ≠ 0 by linarith [hx.2], show 2-x+1 ≠ 0 by linarith [hx.2]]
  ring

private lemma pair (i : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    right invariant i x + left invariant (i+1) x = remnant i x-remnant (i+1) x := by
  have hi := Nat.cast_nonneg (α := ℝ) i
  unfold right left
  push_cast
  rw [weight_eq (by linarith [hx.1]),weight_eq (by linarith [hx.2])]
  unfold remnant
  push_cast
  ring_nf

theorem nonneutral (K : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (∑ i ∈ range K, (right invariant i x + left invariant (i+1) x)) ≤ rho x := by
  have hs (k : ℕ) : (∑ i ∈ range k, (right invariant i x + left invariant (i+1) x)) =
      remnant 0 x-remnant k x := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,ih,pair k hx]; ring
  have h0 : remnant 0 x = rho x := by
    simp only [remnant,rho,Nat.cast_zero,mul_zero,zero_add]
    field_simp [show 1+x ≠ 0 by linarith [hx.1],show 3-x ≠ 0 by linarith [hx.2]]
    ring
  have hk : 0 ≤ remnant K x := by
    have hi := Nat.cast_nonneg (α := ℝ) K
    unfold remnant
    exact mul_nonneg (by norm_num) (add_nonneg (inv_nonneg.mpr (by linarith [hx.1])) (inv_nonneg.mpr (by linarith [hx.2])))
  rw [hs,h0]
  linarith

#print axioms neutral
#print axioms nonneutral
end Arxiv.«2501.03234».ThetaInducedPrefixDensity
