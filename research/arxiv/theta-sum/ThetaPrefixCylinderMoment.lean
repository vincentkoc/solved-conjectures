import ThetaPrefixGridMargins

/-! A fractional moment of the lengths of the finite even-CF cylinders. -/
noncomputable section
open Set Finset Real
namespace Arxiv.«2501.03234».ThetaPrefixCylinderMoment
open ThetaPrefixDigitCells ThetaPrefixWordMass

def len (I : Cell) : ℝ := I.hi-I.lo
def coeff (i : ℕ) : ℝ := 1/((i : ℝ)+1)^(3/2 : ℝ)
def factor : ℝ := 2*(∑' i : ℕ, coeff i)

lemma coeff_pos (i : ℕ) : 0 < coeff i := by unfold coeff; positivity
lemma summable_coeff : Summable coeff := by
  apply ((Real.summable_one_div_nat_add_rpow 1 (3/2)).mpr (by norm_num)).congr
  intro n
  rw [abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)+1)]
  rfl

theorem factor_ge : 2 ≤ factor := by
  have h := summable_coeff.le_tsum 0 (fun n _ => (coeff_pos n).le)
  rw [show coeff 0 = 1 by norm_num [coeff]] at h
  unfold factor
  linarith

private lemma inv_diff {a b z : ℝ} (hz : 0 < z) (ha : z ≤ a) (hab : a ≤ b) :
    a⁻¹-b⁻¹ ≤ (b-a)/z^2 := by
  have hb := hz.trans_le (ha.trans hab)
  rw [show a⁻¹-b⁻¹ = (b-a)/(a*b) by field_simp [(hz.trans_le ha).ne',hb.ne']]
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr hab) (by positivity)
    (by rw [pow_two]; exact mul_le_mul ha (ha.trans hab) hz.le (hz.trans_le ha).le)

lemma branch_length {K : ℕ} (I : Cell) (d : Digit K) :
    len (branch d I) ≤ len I/((d.1.val : ℝ)+1)^2 := by
  obtain ⟨i,b⟩ := d
  let z := (i.val : ℝ)+1
  have hz : 0 < z := by dsimp [z]; positivity
  have h1 : 1 ≤ z := by dsimp [z]; linarith [Nat.cast_nonneg (α := ℝ) i.val]
  have ha := I.bottom
  have hb := I.top
  have hab := I.ordered.le
  cases b
  · change (2*z+I.lo)⁻¹-(2*z+I.hi)⁻¹ ≤ (I.hi-I.lo)/z^2
    simpa only [add_sub_add_left_eq_sub] using inv_diff (a := 2*z+I.lo) (b := 2*z+I.hi) hz (by linarith) (by linarith)
  · change (2*z-I.hi)⁻¹-(2*z-I.lo)⁻¹ ≤ (I.hi-I.lo)/z^2
    simpa only [sub_sub_sub_cancel_left] using inv_diff (a := 2*z-I.hi) (b := 2*z-I.lo) hz (by linarith) (by linarith)

lemma branch_moment {K : ℕ} (I : Cell) (d : Digit K) :
    (len (branch d I))^(3/4 : ℝ) ≤ (len I)^(3/4 : ℝ)*coeff d.1.val := by
  apply (Real.rpow_le_rpow (sub_nonneg.mpr (branch d I).ordered.le) (branch_length I d) (by norm_num : 0 ≤ (3/4 : ℝ))).trans_eq
  rw [Real.div_rpow (show 0 ≤ len I from sub_nonneg.mpr I.ordered.le) (by positivity),← Real.rpow_natCast_mul (by positivity)]
  norm_num [coeff,div_eq_mul_inv]

lemma digit_sum (K : ℕ) : (∑ d : Digit K, coeff d.1.val) ≤ factor := by
  change (∑ d : Fin K × Bool, _) ≤ _
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,← two_mul,← mul_sum,Fin.sum_univ_eq_sum_range]
  exact mul_le_mul_of_nonneg_left (summable_coeff.sum_le_tsum _ (fun n _ => (coeff_pos n).le)) (by norm_num : 0 ≤ (2 : ℝ))

theorem moment (K t : ℕ) : (∑ w : Word K t, (len (cell w))^(3/4 : ℝ)) ≤ factor^t := by
  induction t with
  | zero => change (∑ _ : Unit, (1-0 : ℝ)^(3/4 : ℝ)) ≤ _; simp
  | succ t ih =>
    change (∑ v : Word K t × Digit K, (len (branch v.2 (cell v.1)))^(3/4 : ℝ)) ≤ _
    rw [Fintype.sum_prod_type,pow_succ]
    apply (sum_le_sum (fun w _ => sum_le_sum (fun d _ => branch_moment (cell w) d))).trans
    simp only [← mul_sum,← sum_mul]
    exact mul_le_mul ih (digit_sum K) (sum_nonneg (fun d _ => (coeff_pos d.1.val).le))
      (pow_nonneg (by linarith [factor_ge]) _)

#print axioms branch_length
#print axioms moment
end Arxiv.«2501.03234».ThetaPrefixCylinderMoment
