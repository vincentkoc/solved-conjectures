import Erdos840AutoconvolutionBoxes

/-! Discrete moving-window bounds and the weighted boxes that realize them on the line. -/

namespace Green35Window
open MeasureTheory Finset Erdos840Green35
open scoped Convolution

/-- The ordered mass on the integer sums in `(l,l+h]`. -/
noncomputable def windowMass {n : ℕ} (p : Fin n → ℝ) (l : ℤ) (h : ℕ) : ℝ :=
  ∑ i, ∑ j, if l < (i.val : ℤ) + j.val ∧ (i.val : ℤ) + j.val ≤ l + h then p i * p j else 0

/-- In the unit-interval normalization the strip meeting these sums has length `(h+1)/n`. -/
def WindowCap {n : ℕ} (p : Fin n → ℝ) (M : ℝ) : Prop :=
  ∀ (l : ℤ) (h : ℕ), (n : ℝ) * windowMass p l h ≤ (h + 1 : ℝ) * M

/-- A probability vector on the equal bins. -/
def IsProfile {n : ℕ} (p : Fin n → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- Weighted interval indicators with centers at the prescribed grid sites. -/
noncomputable def boxes {n : ℕ} (p : Fin n → ℝ) (a : Fin n → ℝ) (w t : ℝ) : ℝ :=
  ∑ i, p i * box w (a i) t

theorem boxes_integrable {n : ℕ} (p a : Fin n → ℝ) (w : ℝ) :
    Integrable (boxes p a w) :=
  integrable_finsetSum _ fun i _ => (box_integrable w (a i)).const_mul (p i)

theorem boxes_memLp {n : ℕ} (p a : Fin n → ℝ) (w : ℝ) :
    MemLp (boxes p a w) 2 := by
  apply memLp_finsetSum
  intro i _
  exact (memLp_indicator_const 2 measurableSet_Ico (1 : ℝ)
    (Or.inr measure_Ico_lt_top.ne)).const_mul (p i)

theorem boxes_nonneg {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i)
    (a : Fin n → ℝ) (w t : ℝ) : 0 ≤ boxes p a w t :=
  sum_nonneg fun i _ => mul_nonneg (hp i) (box_nonneg ..)

theorem integral_boxes {n : ℕ} (p a : Fin n → ℝ) (w : ℝ) (hw : 0 ≤ w) :
    (∫ t, boxes p a w t) = (∑ i, p i) * w := by
  unfold boxes
  rw [integral_finsetSum, sum_mul]
  · simp_rw [integral_const_mul,integral_box w _ hw]
  · exact fun i _ => (box_integrable w _).const_mul _

private theorem box_product_integrable (a b w x : ℝ) :
    Integrable (fun t => box w a t * box w b (x-t)) := by
  apply (box_integrable w a).mul_bdd (c := 1)
  · exact ((measurable_const.indicator measurableSet_Ico).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro t
    rw [Real.norm_eq_abs, abs_of_nonneg (box_nonneg ..), box_value]
    split <;> norm_num

private theorem translate_pair (a b w x : ℝ) :
    (∫ t, box w a t * box w b (x-t)) = ∫ t, box w 0 t * box w (a+b) (x-t) := by
  rw [← integral_add_right_eq_self (fun t => box w a t * box w b (x-t)) a]
  apply integral_congr_ae (Filter.Eventually.of_forall _)
  intro t
  simp only [box_value]
  congr 1 <;> congr 1 <;> congr 1 <;> apply propext <;> constructor <;> intro h <;> linarith

/-- Centering the first factor puts the sum of the bin labels in the second indicator. -/
theorem boxes_convolution {n : ℕ} (p a : Fin n → ℝ) (w x : ℝ) :
    (boxes p a w ⋆ boxes p a w) x =
      ∫ t, box w 0 t * (∑ i, ∑ j, (p i * p j) * box w (a i + a j) (x-t)) := by
  let S (b c : Fin n → Fin n → ℝ) (t : ℝ) :=
    ∑ i, ∑ j, (p i * p j) * (box w (b i j) t * box w (c i j) (x-t))
  have expand (b c : Fin n → Fin n → ℝ) :
      (∫ t, S b c t) = ∑ i, ∑ j, (p i*p j) *
        ∫ t, box w (b i j) t * box w (c i j) (x-t) := by
    dsimp only [S]
    rw [integral_finsetSum]
    · apply sum_congr rfl
      intro i _
      rw [integral_finsetSum]
      · simp_rw [integral_const_mul]
      · exact fun j _ => (box_product_integrable ..).const_mul _
    · exact fun i _ => integrable_finsetSum _ fun j _ => (box_product_integrable ..).const_mul _
  change (∫ t, boxes p a w t * boxes p a w (x-t)) = _
  calc
    _ = ∫ t, S (fun i _ => a i) (fun _ j => a j) t := by
      apply integral_congr_ae (Filter.Eventually.of_forall _)
      intro t
      simp only [boxes,S,sum_mul,mul_sum]
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    _ = ∫ t, S (fun _ _ => 0) (fun i j => a i+a j) t := by
      rw [expand,expand]
      simp_rw [translate_pair (a _) (a _) w x]
    _ = _ := by
      apply integral_congr_ae (Filter.Eventually.of_forall _)
      intro t
      simp only [S,mul_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring

/-- A strip with an arbitrary real upper endpoint catches exactly one integer window. -/
theorem weighted_strip {n : ℕ} (p : Fin n → ℝ) {L : ℝ} (hL : 0 < L)
    (h : ℕ) (x : ℝ) :
    (∑ i, ∑ j, p i * p j * box ((h:ℝ)/L) ((i.val:ℝ)/L+j.val/L) x) =
      windowMass p (⌊x*L⌋ - h) h := by
  unfold windowMass
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [box_value]
  have iff' : ((i.val:ℝ)/L+j.val/L ≤ x ∧ x < (i.val:ℝ)/L+j.val/L+h/L) ↔
      ⌊x*L⌋ - (h:ℤ) < (i.val:ℤ)+j.val ∧ (i.val:ℤ)+j.val ≤ ⌊x*L⌋ - h + h := by
    rw [← add_div, ← add_div, div_le_iff₀ hL, lt_div_iff₀ hL]
    rw [sub_add_cancel, sub_lt_iff_lt_add, Int.floor_lt, Int.le_floor]
    push_cast
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  rw [if_congr iff' rfl rfl]
  split <;> simp

/-- For a window-feasible profile the smoothing width `h` bounds the whole convolution. -/
theorem window_convolution {n : ℕ} (p : Fin n → ℝ) (hp : IsProfile p) {M : ℝ}
    (hm : WindowCap p M) (hn : 0 < n) (h : ℕ) {L : ℝ} (hL : 0 < L) (x : ℝ) :
    let a (i : Fin n) := (i.val:ℝ)/L
    let w := (h:ℝ)/L
    (boxes p a w ⋆ boxes p a w) x ≤ w * ((h+1:ℝ)*M/n) := by
  dsimp only
  rw [boxes_convolution]
  have bn : (0:ℝ) < n := by exact_mod_cast hn
  calc
    _ ≤ ∫ t, box ((h:ℝ)/L) 0 t * ((h+1:ℝ)*M/n) := by
      refine integral_mono_of_nonneg ?_ ((box_integrable ..).mul_const _) ?_
      · exact Filter.Eventually.of_forall fun t => mul_nonneg (box_nonneg ..)
          (sum_nonneg fun i _ => sum_nonneg fun j _ =>
            mul_nonneg (mul_nonneg (hp.1 i) (hp.1 j)) (box_nonneg ..))
      · apply Filter.Eventually.of_forall
        intro t
        apply mul_le_mul_of_nonneg_left _ (box_nonneg ..)
        rw [weighted_strip p hL]
        exact (le_div_iff₀ bn).mpr (by simpa only [mul_comm (n:ℝ)] using hm (⌊(x-t)*L⌋-h) h)
    _ = _ := by rw [integral_mul_const,integral_box _ _ (by positivity)]

#print axioms windowMass
#print axioms WindowCap
#print axioms IsProfile
#print axioms boxes
#print axioms boxes_integrable
#print axioms boxes_memLp
#print axioms boxes_nonneg
#print axioms integral_boxes
#print axioms boxes_convolution
#print axioms weighted_strip
#print axioms window_convolution
end Green35Window
