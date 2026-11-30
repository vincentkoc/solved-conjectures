import Green51HiddenFlatDensities

/-! # Normalizing a random row while controlling its total variation -/

open scoped Pointwise

namespace Green51HiddenQuotientExperiments
open Finset Green51HiddenFlatSampling
open scoped Classical
variable {X : Type*} [Fintype X] [Nonempty X]

noncomputable def average (g : X → ℝ) := (∑ x,g x)/(Fintype.card X:ℝ)

theorem row_bias (g : X → ℝ) : |average g-1|≤2*variation g := by
  let N : ℝ := Fintype.card X
  have np : 0< N := by dsimp [N];exact_mod_cast Fintype.card_pos (α:=X)
  have e : average g-1=(∑ x,(g x-1))/N := by
    rw [sum_sub_distrib]
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_one]
    unfold average
    dsimp [N]
    field_simp [show (Fintype.card X:ℝ)≠0 from np.ne']
  rw [e,abs_div,abs_of_pos np]
  have h := div_le_div_of_nonneg_right (abs_sum_le_sum_abs (fun x => g x-1) univ) np.le
  apply h.trans_eq
  change _=2*((∑ x,|g x-1|)/(2*N))
  ring

theorem normalize_variation (g : X → ℝ) (b : ℝ) (bp : 0< b) :
    b*variation (fun x => g x/b)≤ variation g+|b-1|/2 := by
  let N : ℝ := Fintype.card X
  have np : 0< N := by dsimp [N];exact_mod_cast Fintype.card_pos (α:=X)
  have pt (x : X) : b*|g x/b-1|≤|g x-1|+|b-1| := by
    calc
      _ = |b*(g x/b-1)| := by rw [abs_mul,abs_of_pos bp]
      _ = |(g x-1)-(b-1)| := by congr 1;field_simp [bp.ne'] <;> ring
      _ ≤ _ := abs_sub _ _
  have z := sum_le_sum (s:=univ) (fun x _ => pt x)
  rw [←mul_sum,sum_add_distrib] at z
  simp only [sum_const,card_univ,nsmul_eq_mul] at z
  unfold variation
  change b*((∑ x,|g x/b-1|)/(2*N))≤(∑ x,|g x-1|)/(2*N)+|b-1|/2
  calc
    _ = (b*(∑ x,|g x/b-1|))/(2*N) := by ring
    _ ≤ ((∑ x,|g x-1|)+N*|b-1|)/(2*N) := div_le_div_of_nonneg_right z (by positivity)
    _ = _ := by rw [add_div];congr 1;field_simp [np.ne']

theorem small_row_error (g : X → ℝ) {δ : ℝ} (dp : 0<δ) (dl : δ≤1)
    (small : squareError g<(δ/2)^2) : 0< average g ∧ variation (fun x => g x/average g)<δ := by
  have e := quadratic_upper g
  have vp : 2*variation g<δ/2 := by nlinarith
  have bias := row_bias g
  have gap := (abs_le.mp bias).1
  have bp : 1/2< average g := by linarith
  have gp : 0< average g := by linarith
  have q := normalize_variation g (average g) gp
  refine ⟨gp,?_⟩
  by_contra! hn
  have ml := mul_le_mul_of_nonneg_left hn gp.le
  nlinarith [mul_lt_mul_of_pos_right bp dp]

end Green51HiddenQuotientExperiments

#print axioms Green51HiddenQuotientExperiments.row_bias
#print axioms Green51HiddenQuotientExperiments.normalize_variation
#print axioms Green51HiddenQuotientExperiments.small_row_error
