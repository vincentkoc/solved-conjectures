import Green35PolynomialHistogram

/-! Schinzel–Schmidt's normalized coefficient ratio for polynomial squares. -/
namespace Green35Polynomial
open Finset Polynomial Green35Window
open scoped ENNReal

/-- Largest absolute coefficient, including all indices from zero through the degree. -/
noncomputable def height (P : ℝ[X]) : ℝ :=
  (range (P.natDegree+1)).sup' (by simp) (fun i => |P.coeff i|)

theorem height_nonneg (P : ℝ[X]) : 0 ≤ height P :=
  (abs_nonneg _).trans (le_sup' (f := fun i => |P.coeff i|) (by simp : 0 ∈ range (P.natDegree+1)))

theorem coeff_le_height (P : ℝ[X]) (i : ℕ) : |P.coeff i| ≤ height P := by
  by_cases hi : i < P.natDegree+1
  · exact le_sup' (fun k => |P.coeff k|) (mem_range.mpr hi)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i),abs_zero]
    exact height_nonneg P

theorem height_pos {P : ℝ[X]} (pn : P ≠ 0) : 0 < height P :=
  (abs_pos.mpr (leadingCoeff_ne_zero.mpr pn)).trans_le (coeff_le_height P P.natDegree)

private theorem profile_coeffs {n : ℕ} (P : ℝ[X]) (degree : P.natDegree < n) :
    profilePoly (fun i : Fin n => P.coeff i.val) = P := by
  calc
    _ = ∑ i ∈ range n, monomial i (P.coeff i) := Fin.sum_univ_eq_sum_range _ _
    _ = P := (P.as_sum_range' n degree).symm

private theorem sum_coeffs {n : ℕ} (P : ℝ[X]) (degree : P.natDegree < n) :
    (∑ i : Fin n, P.coeff i.val) = P.eval 1 := by
  nth_rw 2 [← profile_coeffs P degree]
  simp [profilePoly,eval_finsetSum]

/-- The numerator of the source ratio is the sum of absolute square coefficients. -/
theorem square_mass {P : ℝ[X]} (nonneg : ∀ i, 0 ≤ P.coeff i) :
    (∑ i ∈ range ((P^2).natDegree+1), |(P^2).coeff i|) = (P.eval 1)^2 := by
  have sq0 (i : ℕ) : 0 ≤ (P^2).coeff i := by
    rw [pow_two,coeff_mul];exact sum_nonneg fun ij _ => mul_nonneg (nonneg _) (nonneg _)
  simp_rw [abs_of_nonneg (sq0 _)]
  rw [← Fin.sum_univ_eq_sum_range (fun i => (P^2).coeff i),
    sum_coeffs (P^2) (Nat.lt_succ_self _),eval_pow]

/-- The published coefficient ratios for polynomials of degree strictly below the budget. -/
def ratios (n : ℕ) : Set ℝ := {r | ∃ P : ℝ[X], P ≠ 0 ∧ P.natDegree < n ∧
  (∀ i, 0 ≤ P.coeff i) ∧ r = (P.eval 1)^2/((n:ℝ)*height (P^2))}

noncomputable def A (n : ℕ) : ℝ := sSup (ratios n)

noncomputable def B : ℝ := (Green35.c ⊤).toReal⁻¹

private theorem profile_scaled {n : ℕ} (p : Fin n → ℝ) (r : ℝ) :
    profilePoly (fun i => r*p i) = C r * profilePoly p := by
  simp [profilePoly,mul_sum,C_mul_monomial]

private theorem eval_pos {n : ℕ} {P : ℝ[X]} (pn : P ≠ 0) (deg : P.natDegree < n)
    (nonneg : ∀ k, 0 ≤ P.coeff k) : 0 < P.eval 1 := by
  rw [← sum_coeffs P deg]
  let i : Fin n := ⟨P.natDegree,deg⟩
  have pos : 0 < P.coeff i.val := lt_of_le_of_ne (nonneg _) (leadingCoeff_ne_zero.mpr pn).symm
  exact pos.trans_le (single_le_sum (fun j _ => nonneg (j : Fin n).val) (mem_univ i))

theorem green_positive : 0 < (Green35.c ⊤).toReal := by
  have v : (1/2:ℝ) ≤ value 1 := by
    apply le_csInf (feasible_nonempty (by decide : 0<1))
    rintro M ⟨_,q,hq,hcap⟩
    have sq := hq.2
    simp at sq
    have hc := hcap (-1) 1
    norm_num [windowMass,sq] at hc
    linarith
  exact (by norm_num : (0:ℝ)<1/2).trans_le (v.trans (bracket (by decide : 0<1)).1.1)

/-- Embedding the coefficient vector as a unit-interval histogram recovers the source's upper bound. -/
theorem ratio_le_B {n : ℕ} (hn : 0<n) {r : ℝ} (hr : r ∈ ratios n) : r ≤ B := by
  obtain ⟨P,pn,deg,nonneg,rfl⟩ := hr
  let s := P.eval 1
  have sp : 0<s := eval_pos pn deg nonneg
  let p (i : Fin n) := s⁻¹*P.coeff i.val
  have prob : IsProfile p := by
    refine ⟨fun i => mul_nonneg (inv_nonneg.mpr sp.le) (nonneg _),?_⟩
    dsimp only [p]
    rw [← mul_sum,sum_coeffs P deg,inv_mul_cancel₀ sp.ne']
  let H := height (P^2)
  have Hpos : 0 < H := height_pos (pow_ne_zero _ pn)
  have cap (k : ℕ) : ((profilePoly p)^2).coeff k ≤ s⁻¹^2*H := by
    change ((profilePoly (fun i : Fin n => s⁻¹*P.coeff i.val))^2).coeff k ≤ _
    rw [profile_scaled,profile_coeffs P deg,mul_pow,← C_pow,coeff_C_mul]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (coeff_le_height _ _)) (sq_nonneg _)
  have bound := green_le_coeff_cap hn prob (mul_nonneg (sq_nonneg _) Hpos.le) cap
  have realBound := ENNReal.toReal_mono ENNReal.ofReal_ne_top bound
  rw [ENNReal.toReal_ofReal (by positivity)] at realBound
  have cpos := green_positive
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  change s^2/(n*H) ≤ ((Green35.c ⊤).toReal)⁻¹
  rw [← one_div,div_le_div_iff₀ (mul_pos np Hpos) cpos,one_mul]
  calc
    _ ≤ s^2*(n*(s⁻¹^2*H)) := mul_le_mul_of_nonneg_left realBound (sq_nonneg s)
    _ = _ := by field_simp

#print axioms height
#print axioms height_nonneg
#print axioms coeff_le_height
#print axioms height_pos
#print axioms square_mass
#print axioms ratios
#print axioms A
#print axioms B
#print axioms green_positive
#print axioms ratio_le_B
end Green35Polynomial
