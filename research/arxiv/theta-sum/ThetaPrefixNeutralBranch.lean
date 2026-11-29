import ThetaPrefixInterlacing

/-! A parabolic inverse branch majorizes every iterate of the full signed transfer. -/
noncomputable section
open Set
namespace Arxiv.«2501.03234».ThetaPrefixNeutralBranch
open ThetaPrefixInterlacing

def density : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n+1 => full (density n)

def errorTerm (n : ℕ) (x : ℝ) : ℝ := left (density n) 0 x - density (n+1) x

def envelope (n : ℕ) (x : ℝ) : ℝ := ((1+(n : ℝ)*(1-x))⁻¹)^2

theorem density_cone (n : ℕ) : Cone (density n) := by
  induction n with
  | zero => exact ⟨fun _ _ => zero_le_one, fun _ _ _ _ _ => le_rfl⟩
  | succ n ih => exact full_cone ih

private lemma composition (n : ℕ) {a : ℝ} (ha : 1 ≤ a) :
    envelope n a⁻¹ * (a⁻¹)^2 = ((a+(n : ℝ)*(a-1))⁻¹)^2 := by
  have ha' : a ≠ 0 := by linarith
  unfold envelope
  rw [← mul_pow, ← mul_inv_rev]
  congr 2
  field_simp

theorem density_le (n : ℕ) {x : ℝ} (hx : x ∈ (Icc (0 : ℝ) 1)) : density n x ≤ envelope n x := by
  induction n generalizing x with
  | zero => simp [density,envelope]
  | succ n ih =>
    have ha : 1 ≤ 2-x := by linarith [hx.2]
    have hm : (2-x)⁻¹ ∈ (Icc (0 : ℝ) 1) :=
      ⟨inv_nonneg.mpr (by linarith), (inv_le_one₀ (by linarith : 0 < 2-x)).mpr ha⟩
    have hu := (defect_bounds (density_cone n) hx).1
    have he : left (density n) 0 x = density n (2-x)⁻¹ * ((2-x)⁻¹)^2 := by
      norm_num [left,weight]
    rw [he] at hu
    apply (sub_nonneg.mp hu).trans
    apply (mul_le_mul_of_nonneg_right (ih hm) (sq_nonneg _)).trans_eq
    rw [composition n ha]
    unfold envelope
    push_cast
    congr 2
    ring

theorem error_bounds (n : ℕ) {x : ℝ} (hx : x ∈ (Icc (0 : ℝ) 1)) :
    0 ≤ errorTerm n x ∧ errorTerm n x ≤ (((n : ℝ)+2)⁻¹)^2 := by
  obtain ⟨h0,h1⟩ := defect_bounds (density_cone n) hx
  refine ⟨h0,h1.trans ?_⟩
  have ha : 1 ≤ 2+x := by linarith [hx.1]
  have hm : (2+x)⁻¹ ∈ (Icc (0 : ℝ) 1) :=
    ⟨inv_nonneg.mpr (by linarith), (inv_le_one₀ (by linarith : 0 < 2+x)).mpr ha⟩
  have he : right (density n) 0 x = density n (2+x)⁻¹ * ((2+x)⁻¹)^2 := by
    norm_num [right,weight]
  rw [he]
  apply (mul_le_mul_of_nonneg_right (density_le n hm) (sq_nonneg _)).trans
  rw [composition n ha]
  have he' : (n : ℝ)+2 ≤ 2+x+(n : ℝ)*(2+x-1) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hx.1, hx.1]
  exact pow_le_pow_left₀ (by positivity) ((inv_le_inv₀ (by linarith) (by positivity)).mpr he') 2

theorem error_endpoint (n : ℕ) : errorTerm n 1 = 0 := by
  unfold errorTerm
  rw [density,endpoint (density_cone n)]
  norm_num [left,weight]

private lemma weight_cont {w : ℝ → ℝ} (hw : ContinuousOn w (Icc (0 : ℝ) 1)) :
    ContinuousOn (weight w) (Ici 1) := by
  have invc : ContinuousOn (fun x : ℝ => x⁻¹) (Ici 1) :=
    continuousOn_id.inv₀ fun x hx => ne_of_gt (lt_of_lt_of_le zero_lt_one hx)
  have hm : MapsTo (fun x : ℝ => x⁻¹) (Ici 1) (Icc (0 : ℝ) 1) := by
    intro x hx
    have h : 1 ≤ x := hx
    exact ⟨inv_nonneg.mpr (by linarith),(inv_le_one₀ (by linarith : 0 < x)).mpr h⟩
  exact (hw.comp invc hm).mul (invc.pow 2)

lemma left_cont {w : ℝ → ℝ} (hw : ContinuousOn w (Icc (0 : ℝ) 1)) (n : ℕ) :
    ContinuousOn (left w n) (Icc (0 : ℝ) 1) := by
  apply (weight_cont hw).comp (continuous_const.sub continuous_id).continuousOn
  intro x hx
  change 1 ≤ 2*((n : ℝ)+1)-x
  linarith [hx.2, Nat.cast_nonneg (α := ℝ) n]

lemma right_cont {w : ℝ → ℝ} (hw : ContinuousOn w (Icc (0 : ℝ) 1)) (n : ℕ) :
    ContinuousOn (right w n) (Icc (0 : ℝ) 1) := by
  apply (weight_cont hw).comp (continuous_const.add continuous_id).continuousOn
  intro x hx
  change 1 ≤ 2*((n : ℝ)+1)+x
  linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]

theorem density_cont (n : ℕ) : ContinuousOn (density n) (Icc (0 : ℝ) 1) := by
  induction n with
  | zero => exact continuousOn_const
  | succ n ih =>
    have hw := density_cone n
    apply continuousOn_tsum (fun i => (left_cont ih i).sub (right_cont ih i))
      (summable_majorant.mul_left (density n 1))
    intro i x hx
    obtain ⟨h0,h1,h2⟩ := between hw i hx
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h2)]
    exact (sub_le_self _ (h0.trans h1)).trans (left_bound hw i hx)

theorem error_cont (n : ℕ) : ContinuousOn (errorTerm n) (Icc (0 : ℝ) 1) :=
  (left_cont (density_cont n) 0).sub (density_cont (n+1))

#print axioms density_le
#print axioms error_bounds
#print axioms error_endpoint
#print axioms error_cont

end Arxiv.«2501.03234».ThetaPrefixNeutralBranch
