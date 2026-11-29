import ThetaUnsignedPrefixCutoff
import ThetaPrefixNeutralBranch

/-! Total Jacobian of all admissible finite ECF branch words on a small interval. -/
noncomputable section
open Set Finset MeasureTheory
namespace Arxiv.«2501.03234».ThetaPrefixCutoffJacobian
open ThetaPrefixInterlacing ThetaPrefixNeutralBranch ThetaUnsignedPrefixCutoff

def transfer (K : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ range K, (left f i x + right f i x)

def jacobian (K : ℕ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | j+1 => transfer K (jacobian K j)

private theorem reciprocal_strict {a : ℝ} (ha : 1 < a) : a⁻¹ ∈ Ico (0 : ℝ) 1 :=
  ⟨inv_nonneg.mpr (by linarith), (inv_lt_one₀ (by linarith)).mpr ha⟩

theorem dominated (K j : ℕ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    0 ≤ jacobian K j x ∧ jacobian K j x ≤ invariant x := by
  induction j generalizing x with
  | zero =>
    have hpos : 0 < 1-x^2 := by nlinarith [mul_pos (sub_pos.mpr hx.2) (show 0 < 1+x by linarith [hx.1])]
    exact ⟨zero_le_one,(one_le_inv₀ hpos).mpr (by nlinarith [sq_nonneg x])⟩
  | succ j ih =>
    have side {a : ℝ} (ha : 1 < a) :
        0 ≤ weight (jacobian K j) a ∧ weight (jacobian K j) a ≤ weight invariant a := by
      obtain ⟨hl,hr⟩ := ih (reciprocal_strict ha)
      exact ⟨mul_nonneg hl (sq_nonneg _), mul_le_mul_of_nonneg_right hr (sq_nonneg _)⟩
    have term (i : ℕ) : 0 ≤ left (jacobian K j) i x + right (jacobian K j) i x ∧
        left (jacobian K j) i x + right (jacobian K j) i x ≤ left invariant i x + right invariant i x := by
      have h := Nat.cast_nonneg (α := ℝ) i
      have hl := side (a := 2*((i : ℝ)+1)-x) (by linarith [hx.2])
      have hr := side (a := 2*((i : ℝ)+1)+x) (by linarith [hx.1])
      exact ⟨add_nonneg hl.1 hr.1,add_le_add hl.2 hr.2⟩
    simp only [jacobian,transfer]
    refine ⟨sum_nonneg (fun i _ => (term i).1),(sum_le_sum (s := range K) (fun i _ => (term i).2)).trans ?_⟩
    rw [finite_transfer K hx]
    exact sub_le_self _ (tail_nonneg K hx)

theorem continuous (K j : ℕ) : ContinuousOn (jacobian K j) (Icc (0 : ℝ) 1) := by
  induction j with
  | zero => exact continuousOn_const
  | succ j ih =>
    simp only [jacobian,transfer]
    exact continuousOn_finsetSum (range K) fun i _ => (left_cont ih i).add (right_cont ih i)

theorem hole_mass (K j : ℕ) {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) (1/2)) :
    (∫ x in (0 : ℝ)..δ, jacobian K j x) ≤ (4/3)*δ := by
  have hc : IntervalIntegrable (jacobian K j) volume 0 δ := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hδ.1]
    exact (continuous K j).mono (Icc_subset_Icc_right (by linarith [hδ.2]))
  have h := intervalIntegral.integral_mono_on (μ := volume) hδ.1 hc
    (intervalIntegrable_const (c := (4/3 : ℝ))) (fun x hx =>
      (dominated K j (x := x) ⟨hx.1,by linarith [hx.2,hδ.2]⟩).2.trans
        (small_hole ⟨hx.1,hx.2.trans hδ.2⟩))
  simpa [mul_comm,mul_div_assoc] using h

#print axioms dominated
#print axioms hole_mass

end Arxiv.«2501.03234».ThetaPrefixCutoffJacobian
