import ThetaPrefixInterlacing

/-! Finite-cutoff transfer of Schweiger's invariant ECF density, in half-density normalization. -/
noncomputable section
open Set Finset
namespace Arxiv.«2501.03234».ThetaUnsignedPrefixCutoff
open ThetaPrefixInterlacing

def invariant (x : ℝ) : ℝ := (1-x^2)⁻¹

def remaining (n : ℕ) (x : ℝ) : ℝ :=
  (1/2)*(((2*(n : ℝ)+1)-x)⁻¹+((2*(n : ℝ)+1)+x)⁻¹)

theorem weight_eq {a : ℝ} (ha : 1 < a) : weight invariant a =
    (1/2)*((a-1)⁻¹-(a+1)⁻¹) := by
  have h0 : a ≠ 0 := by linarith
  have h1 : a-1 ≠ 0 := by linarith
  have h2 : a+1 ≠ 0 := by linarith
  have h3 : a^2-1 ≠ 0 := by nlinarith [mul_pos (sub_pos.mpr ha) (show 0 < a+1 by linarith)]
  have he : 1-(a⁻¹)^2 = (a^2-1)/a^2 := by
    rw [inv_pow]
    field_simp
  unfold weight invariant
  rw [he,inv_div,inv_pow]
  field_simp [h0,h1,h2,h3]
  <;> ring

theorem difference (n : ℕ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    left invariant n x + right invariant n x = remaining n x - remaining (n+1) x := by
  have hn := Nat.cast_nonneg (α := ℝ) n
  unfold left right
  rw [weight_eq (by linarith [hx.2]),weight_eq (by linarith [hx.1])]
  unfold remaining
  push_cast
  ring_nf

theorem normalisation {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : remaining 0 x = invariant x := by
  have h : 0 < 1-x^2 := by nlinarith [mul_pos (sub_pos.mpr hx.2) (show 0 < 1+x by linarith [hx.1])]
  unfold remaining invariant
  simp only [Nat.cast_zero,mul_zero,zero_add]
  have h1 : 1-x ≠ 0 := ne_of_gt (by linarith [hx.2])
  have h2 : 1+x ≠ 0 := ne_of_gt (by linarith [hx.1])
  field_simp [h1,h2,h.ne']
  <;> ring

theorem finite_transfer (N : ℕ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    (∑ n ∈ range N, (left invariant n x + right invariant n x)) =
      invariant x - remaining N x := by
  induction N with
  | zero => simp [normalisation hx]
  | succ n ih =>
    rw [sum_range_succ,ih,difference n hx]
    ring

theorem tail_nonneg (n : ℕ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : 0 ≤ remaining n x := by
  have h := Nat.cast_nonneg (α := ℝ) n
  unfold remaining
  apply mul_nonneg (by norm_num)
  exact add_nonneg (inv_nonneg.mpr (by linarith [hx.2])) (inv_nonneg.mpr (by linarith [hx.1]))

theorem small_hole {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1/2)) : invariant x ≤ 4/3 := by
  have h : x^2 ≤ (1/2 : ℝ)^2 := pow_le_pow_left₀ hx.1 hx.2 2
  have hp : 0 < 1-x^2 := by linarith
  unfold invariant
  rw [← one_div,div_le_div_iff₀ hp (by norm_num)]
  linarith

#print axioms finite_transfer
#print axioms small_hole

end Arxiv.«2501.03234».ThetaUnsignedPrefixCutoff
