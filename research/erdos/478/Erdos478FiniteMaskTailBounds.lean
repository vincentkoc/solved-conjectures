import Erdos478PopulationMaskConcentration

/-! Two-sided tails for functions with bounded single-index changes
under the same finite Bernoulli mask. -/
namespace Erdos478.ThinnedImages
open Finset SampledRepeats
open scoped Classical
variable {α : Type*} [DecidableEq α]

noncomputable def chance (V : Finset α) (s : ℝ) (P : Finset α → Prop) : ℝ :=
  weighted V s (fun J ↦ if P J then 1 else 0)

theorem upper_tail (V : Finset α) {s c δ : ℝ} (s0 : 0≤s) (s1 : s≤1) (c1 : 1≤c)
    (d0 : 0≤δ) (d1 : δ≤1) (f : Finset α → ℝ) (bound : boundedSteps V f c) :
    chance V s (fun J ↦ weighted V s f+V.card*δ≤f J)≤Real.exp (-(V.card:ℝ)*δ^2/(4*c^2)) := by
  let t := δ/(2*c^2)
  have cp : 0<c := by linarith
  have tp : 0≤t := div_nonneg d0 (by positivity)
  have scale : |t| *c≤1 := by
    rw [abs_of_nonneg tp]
    dsimp [t]
    rw [div_mul_eq_mul_div,div_le_one (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right d1 cp.le]
  let a := weighted V s f+V.card*δ
  have mark : Real.exp (t*a)*chance V s (fun J ↦ a≤f J)≤weighted V s (fun J ↦ Real.exp (t*f J)) := by
    rw [chance,←mask_scale]
    apply weighted_mono V s0 s1
    intro J _
    split_ifs with h
    · simpa only [mul_one] using Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h tp)
    · rw [mul_zero];exact (Real.exp_pos _).le
  have mg := mask_mgf V s0 s1 scale f bound
  rw [mul_comm] at mark
  apply ((le_div_iff₀ (Real.exp_pos (t*a))).mpr mark).trans
  apply (div_le_div_of_nonneg_right mg (Real.exp_pos _).le).trans_eq
  rw [←Real.exp_sub]
  congr 1
  dsimp [t,a]
  field_simp
  ring

theorem absolute_tail (V : Finset α) {s c δ : ℝ} (s0 : 0≤s) (s1 : s≤1) (c1 : 1≤c)
    (d0 : 0≤δ) (d1 : δ≤1) (f : Finset α → ℝ) (bound : boundedSteps V f c) :
    chance V s (fun J ↦ V.card*δ≤|f J-weighted V s f|)≤2*Real.exp (-(V.card:ℝ)*δ^2/(4*c^2)) := by
  let g (J : Finset α) := -f J
  have gb : boundedSteps V g c := by
    intro J sub i hi fresh
    simpa only [g,neg_sub_neg,abs_sub_comm] using bound J sub i hi fresh
  have eg : weighted V s g= -weighted V s f := by
    simpa only [g,neg_one_mul] using mask_scale V s (-1) f
  have plus := upper_tail V s0 s1 c1 d0 d1 f bound
  have minus := upper_tail V s0 s1 c1 d0 d1 g gb
  let U (J : Finset α) := weighted V s f+V.card*δ≤f J
  let D (J : Finset α) := weighted V s g+V.card*δ≤g J
  have le : chance V s (fun J ↦ V.card*δ≤|f J-weighted V s f|)≤chance V s U+chance V s D := by
    unfold chance
    rw [show ∀ h k : Finset α → ℝ,weighted V s h+weighted V s k=weighted V s (fun J ↦ h J+k J) by
      intro h k;simp only [weighted,mul_add,sum_add_distrib]]
    apply weighted_mono V s0 s1
    intro J _
    have covers (h : V.card*δ≤|f J-weighted V s f|) : U J ∨ D J := by
      change weighted V s f+V.card*δ≤f J ∨ weighted V s g+V.card*δ≤ -f J
      rw [eg]
      by_cases positive : 0≤f J-weighted V s f
      · rw [abs_of_nonneg positive] at h;left;linarith
      · rw [abs_of_neg (lt_of_not_ge positive)] at h;right;linarith
    split_ifs <;> norm_num
    tauto
  exact le.trans ((add_le_add plus minus).trans_eq (two_mul _).symm)

end Erdos478.ThinnedImages

#print axioms Erdos478.ThinnedImages.chance
#print axioms Erdos478.ThinnedImages.upper_tail
#print axioms Erdos478.ThinnedImages.absolute_tail
