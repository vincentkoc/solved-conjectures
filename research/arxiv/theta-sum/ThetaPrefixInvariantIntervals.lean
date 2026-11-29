import ThetaPrefixCellIntegral

/-! Invariant interval length controls the regularity of every signed prefix density. -/
noncomputable section
open Set Finset MeasureTheory
namespace Arxiv.«2501.03234».ThetaPrefixInvariantIntervals
open ThetaUnsignedPrefixCutoff ThetaPrefixCellIntegral ThetaPrefixInterlacing

def length (a b : ℝ) : ℝ := ∫ x in a..b, invariant x

theorem density_cont : ContinuousOn invariant (Set.Ico (0 : ℝ) 1) := by
  apply (continuous_const.sub (continuous_id.pow 2)).continuousOn.inv₀
  intro x hx
  change 1-x^2 ≠ 0
  nlinarith [mul_pos (sub_pos.mpr hx.2) (show 0 < 1+x by linarith [hx.1])]

lemma unit_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    uIcc a b ⊆ Set.Ico 0 1 := by
  rw [uIcc_of_le hab]
  exact fun _ hx => ⟨ha.trans hx.1,hx.2.trans_lt hb⟩

lemma integrable {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    IntervalIntegrable invariant volume a b := (density_cont.mono (unit_sub ha hab hb)).intervalIntegrable

lemma lower {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) : b-a ≤ length a b := by
  have h := intervalIntegral.integral_mono_on (μ := volume) hab (intervalIntegrable_const (c := (1:ℝ)))
    (integrable ha hab hb) (fun x hx => (ThetaPrefixCutoffJacobian.dominated 0 0
      (x := x) ⟨ha.trans hx.1,hx.2.trans_lt hb⟩).2)
  simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_one,length] using h

lemma upper {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/2) :
    length a b ≤ (4/3)*(b-a) := by
  have h := intervalIntegral.integral_mono_on (μ := volume) hab (integrable ha hab (by linarith))
    (intervalIntegrable_const (c := (4/3 : ℝ))) (fun x hx => small_hole ⟨ha.trans hx.1,hx.2.trans hb⟩)
  simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_comm (b-a),length] using h

theorem coordinates (i : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    (0 ≤ inc i a ∧ inc i a ≤ inc i b ∧ inc i b < 1) ∧
    (0 ≤ dec i b ∧ dec i b ≤ dec i a ∧ dec i a < 1) := by
  have hi := Nat.cast_nonneg (α := ℝ) i
  unfold inc dec
  constructor <;> refine ⟨inv_nonneg.mpr (by linarith),(inv_le_inv₀ (by linarith) (by linarith)).mpr (by linarith),
    (inv_lt_one₀ (by linarith)).mpr (by linarith)⟩

private lemma weight_integrals (i : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    IntervalIntegrable (left invariant i) volume a b ∧ IntervalIntegrable (right invariant i) volume a b := by
  have ci : ContinuousOn (inc i) (uIcc a b) := by
    apply (continuous_const.sub continuous_id).continuousOn.inv₀
    intro x hx
    have hm := unit_sub ha hab hb hx
    change 2*((i : ℝ)+1)-x ≠ 0
    linarith [Nat.cast_nonneg (α := ℝ) i,hm.2]
  have cd : ContinuousOn (dec i) (uIcc a b) := by
    apply (continuous_const.add continuous_id).continuousOn.inv₀
    intro x hx
    have hm := unit_sub ha hab hb hx
    change 2*((i : ℝ)+1)+x ≠ 0
    linarith [Nat.cast_nonneg (α := ℝ) i,hm.1]
  have mi : MapsTo (inc i) (uIcc a b) (Set.Ico 0 1) := by
    intro x hx
    have hm := unit_sub ha hab hb hx
    have e := (coordinates i hm.1 le_rfl hm.2).1
    exact ⟨e.1,e.2.2⟩
  have md : MapsTo (dec i) (uIcc a b) (Set.Ico 0 1) := by
    intro x hx
    have hm := unit_sub ha hab hb hx
    have e := (coordinates i hm.1 le_rfl hm.2).2
    exact ⟨e.1,e.2.2⟩
  exact ⟨((density_cont.comp ci mi).mul (ci.pow 2)).intervalIntegrable,
    ((density_cont.comp cd md).mul (cd.pow 2)).intervalIntegrable⟩

theorem contraction (N : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    (∑ i ∈ range N, (length (inc i a) (inc i b) + length (dec i b) (dec i a))) ≤ length a b := by
  have hpair i := weight_integrals i ha hab hb
  have he (i : ℕ) : length (inc i a) (inc i b)+length (dec i b) (dec i a) =
      ∫ x in a..b, (left invariant i x + right invariant i x) := by
    rw [intervalIntegral.integral_add (hpair i).1 (hpair i).2,integral_inc _ _ ha hab hb.le,
      integral_dec _ _ ha hab hb.le]
    rfl
  simp_rw [he]
  rw [← intervalIntegral.integral_finsetSum (f := fun i x => left invariant i x + right invariant i x)
    (fun i _ => (hpair i).1.add (hpair i).2)]
  have hi := IntervalIntegrable.sum (range N) (fun i _ => (hpair i).1.add (hpair i).2)
  apply intervalIntegral.integral_mono_on (μ := volume) hab _ (integrable ha hab hb)
  · intro x hx
    have hm : x ∈ Set.Ico (0:ℝ) 1 := ⟨ha.trans hx.1,hx.2.trans_lt hb⟩
    rw [finite_transfer N hm]
    exact sub_le_self _ (tail_nonneg N hm)
  · have eqf : (fun x => ∑ i ∈ range N, (left invariant i x + right invariant i x)) =
        ∑ i ∈ range N, (left invariant i + right invariant i) := by
      funext x
      simp
    rw [eqf]
    exact hi

#print axioms contraction

end Arxiv.«2501.03234».ThetaPrefixInvariantIntervals
