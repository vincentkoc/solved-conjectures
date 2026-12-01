import SquareRootShiftMoments

/-! The first differing integral power sum controls the comparison at an explicit translate. -/

set_option pp.fullNames true

namespace PolyTime.RadicalShift

open Real

noncomputable def lead (a b : List ℕ) (r : ℕ) : ℝ :=
  coeff r * ((moment a r : ℝ) - moment b r)

theorem expansion_difference {a b : List ℕ} {r : ℕ} (T : ℝ)
    (lower : ∀ j < r, moment a j = moment b j) :
    expansion a r T - expansion b r T = lead a b r / T^r := by
  unfold expansion lead
  rw [← Finset.sum_sub_distrib,Finset.sum_range_succ]
  have h : ∑ j ∈ Finset.range r, (coeff j * ((moment a j : ℝ)/T^j) -
      coeff j * ((moment b j : ℝ)/T^j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [lower j (Finset.mem_range.mp hj), sub_self]
  rw [h,zero_add]
  ring

theorem first_difference_error {a b : List ℕ} {r H : ℕ} {T : ℝ} (hT : 0<T)
    (width : ∀ m ∈ a++b, m ≤ H) (lower : ∀ j < r, moment a j = moment b j)
    (height : 2 * (a.length+b.length:ℝ) * (H:ℝ)^(r+1) ≤ T) :
    |normalized a T - normalized b T - lead a b r / T^r| ≤ |coeff r|/(2*T^r) := by
  have ha := list_remainder a r hT (fun m hm => width m (List.mem_append_left _ hm))
  have hb := list_remainder b r hT (fun m hm => width m (List.mem_append_right _ hm))
  rw [← expansion_difference T lower,show normalized a T-normalized b T-(expansion a r T-expansion b r T)=
    (normalized a T-expansion a r T)-(normalized b T-expansion b r T) by ring]
  calc
    _ ≤ _ := abs_sub _ _
    _ ≤ _ := add_le_add ha hb
    _ = (a.length+b.length:ℝ) * |coeff (r+1)| * ((H:ℝ)/T)^(r+1) := by ring
    _ ≤ (a.length+b.length:ℝ) * |coeff r| * ((H:ℝ)/T)^(r+1) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (coeff_decreases r) (by positivity)) (by positivity)
    _ = |coeff r| * ((2*(a.length+b.length:ℝ)*(H:ℝ)^(r+1))/T) / (2*T^r) := by
      rw [div_pow,pow_succ T]
      field_simp
    _ ≤ |coeff r| * 1 / (2*T^r) := by
      gcongr
      exact (div_le_one hT).mpr height
    _ = _ := by rw [mul_one]

theorem integral_moment_gap {x y : ℕ} (hne : x ≠ y) : (1:ℝ) ≤ |(x:ℝ)-y| := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [abs_of_nonpos (by exact sub_nonpos.mpr (by exact_mod_cast h.le) : (x:ℝ)-y ≤ 0)]
    have one : (x:ℝ)+1 ≤ y := by exact_mod_cast h
    linarith
  · rw [abs_of_nonneg (by exact sub_nonneg.mpr (by exact_mod_cast h.le) : 0 ≤ (x:ℝ)-y)]
    have one : (y:ℝ)+1 ≤ x := by exact_mod_cast h
    linarith

#print axioms PolyTime.RadicalShift.first_difference_error
#print axioms PolyTime.RadicalShift.integral_moment_gap

end PolyTime.RadicalShift
