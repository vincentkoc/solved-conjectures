import Green35PolynomialSmoothing
import Green35WindowLimit

/-! The step function associated to a nonnegative polynomial square. -/
namespace Green35Polynomial
open Finset Polynomial Green35Window Erdos840Green35 MeasureTheory
open scoped Convolution ENNReal

private theorem single_window {n : ℕ} (p : Fin n → ℝ) {H : ℝ} (hH : 0 ≤ H)
    (cap : ∀ k, ((profilePoly p)^2).coeff k ≤ H) (k : ℤ) :
    windowMass p (k-1) 1 ≤ H := by
  by_cases hk : 0 ≤ k
  · have z := window_coeff p 1 k.toNat
    rw [Int.toNat_of_nonneg hk] at z
    have eq : ((profilePoly p)^2).coeff k.toNat = windowMass p (k-1) 1 := by simpa [intervalPoly] using z
    rw [← eq];exact cap _
  · have z : windowMass p (k-1) 1 = 0 := by
      unfold windowMass
      apply sum_eq_zero;intro i _
      apply sum_eq_zero;intro j _
      rw [if_neg];omega
    simpa [z] using hH

private theorem window_scale {n : ℕ} (p : Fin n → ℝ) (r : ℝ) (l : ℤ) (h : ℕ) :
    windowMass (fun i => r*p i) l h = r^2 * windowMass p l h := by
  simp only [windowMass,mul_sum]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  split <;> ring

/-- The normalized square's largest coefficient times the degree budget
is an upper bound on the unit-interval autoconvolution constant. -/
theorem green_le_coeff_cap {n : ℕ} (hn : 0<n) {p : Fin n → ℝ} (hp : IsProfile p)
    {H : ℝ} (hH : 0≤H) (cap : ∀ k, ((profilePoly p)^2).coeff k ≤ H) :
    Green35.c ⊤ ≤ ENNReal.ofReal ((n:ℝ)*H) := by
  let L : ℝ := n
  let w := 1/L
  let a (i : Fin n) := (i.val:ℝ)/L
  let q (i : Fin n) := L*p i
  let f := boxes q a w
  have lp : 0<L := by dsimp [L];exact_mod_cast hn
  have wp : 0<w := by dsimp [w];positivity
  have qpos (i : Fin n) : 0≤q i := mul_nonneg lp.le (hp.1 i)
  have pos : ∀ t, 0≤f t := boxes_nonneg qpos a w
  have density : Green35.IsUnitIntervalDensity f := by
    refine ⟨boxes_integrable q a w,pos,?_,?_⟩
    · intro t ht;by_contra out
      apply ht
      apply sum_eq_zero
      intro i _
      rw [box_value,if_neg,mul_zero]
      rintro ⟨lo,hi⟩
      have imax : (i.val:ℝ)+1≤L := by dsimp [L];exact_mod_cast i.isLt
      apply out
      have upper : a i+w≤1 := by
        dsimp only [a,w];rw [← add_div,div_le_one lp];exact imax
      exact ⟨(by dsimp [a];positivity : 0≤a i).trans lo,hi.le.trans upper⟩
    · rw [integral_boxes _ _ _ wp.le]
      simp only [q,←mul_sum,hp.2,mul_one,w]
      field_simp
  apply (sInf_le ⟨f,density,rfl⟩ : Green35.c ⊤ ≤ _).trans
  rw [eLpNorm_exponent_top]
  apply eLpNormEssSup_le_of_ae_bound
  apply Filter.Eventually.of_forall
  intro x
  have nonneg : 0 ≤ (f ⋆ f) x := by
    change 0 ≤ ∫ t, f t*f (x-t)
    exact integral_nonneg fun t => mul_nonneg (pos t) (pos _)
  rw [Real.norm_eq_abs,abs_of_nonneg nonneg]
  dsimp only [f]
  rw [boxes_convolution]
  calc
    _ ≤ ∫ t, box w 0 t * (L^2*H) := by
      refine integral_mono_of_nonneg ?_ ((box_integrable ..).mul_const _) ?_
      · exact Filter.Eventually.of_forall fun t => mul_nonneg (box_nonneg ..)
          (sum_nonneg fun i _ => sum_nonneg fun j _ =>
            mul_nonneg (mul_nonneg (qpos i) (qpos j)) (box_nonneg ..))
      · apply Filter.Eventually.of_forall;intro t
        apply mul_le_mul_of_nonneg_left _ (box_nonneg ..)
        have eq := weighted_strip q lp 1 (x-t)
        simp only [Nat.cast_one] at eq
        rw [eq,window_scale]
        exact mul_le_mul_of_nonneg_left (single_window p hH cap _) (sq_nonneg L)
    _ = _ := by
      rw [integral_mul_const,integral_box _ _ wp.le]
      change 1/L*(L^2*H)=L*H
      field_simp

#print axioms green_le_coeff_cap
end Green35Polynomial
