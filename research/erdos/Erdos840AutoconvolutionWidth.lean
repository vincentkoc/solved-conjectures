import Erdos840AutoconvolutionHalf

/-! A finite width choice for the autoconvolution estimate, including zero deficit. -/
namespace Erdos840Green35
open Finset
open scoped Pointwise ENNReal

private theorem choose_width (N D : ℕ) : ∃ h : ℕ,0<h ∧
    (((N:ℝ)+h)*((h:ℝ)+D)/h)≤(Real.sqrt N+Real.sqrt D)^2+1 := by
  let r := Real.sqrt N*Real.sqrt D
  let h := ⌊r⌋₊+1
  have rp : 0≤r := by dsimp [r];positivity
  have hp : (0:ℝ)<h := by exact_mod_cast Nat.succ_pos _
  have small : (h:ℝ)≤r+1 := by
    dsimp [h]
    push_cast
    linarith [Nat.floor_le rp]
  have large : r≤h := by
    dsimp [h]
    push_cast
    exact (Nat.lt_floor_add_one r).le
  have prod : r^2=(N:ℝ)*D := by
    dsimp [r]
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt (Nat.cast_nonneg _)]
  have frac : (N:ℝ)*D/h≤r := (div_le_iff₀ hp).mpr (by
    rw [←prod,sq]
    exact mul_le_mul_of_nonneg_left large rp)
  refine ⟨h,Nat.succ_pos _,?_⟩
  have split : ((N:ℝ)+h)*((h:ℝ)+D)/h=N+D+(h:ℝ)+(N:ℝ)*D/h := by field_simp;ring
  rw [split]
  dsimp [r] at small frac
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg N),Real.sq_sqrt (Nat.cast_nonneg D)]

/-- An optimized finite bound on deficit. Both normalizations have the
same error, and rounding the smoothing width costs at most one. -/
theorem optimized (A : Finset ℕ) (N : ℕ) (nonempty : A.Nonempty) (sub : A⊆Icc 1 N) :
    let D := ((A.card+1).choose 2-(A+A).card:ℕ)
    let R := (Real.sqrt N+Real.sqrt D)^2+1
    (Green35.c ⊤).toReal*(A.card:ℝ)^2≤2*R ∧ Constant1a.C1a*(A.card:ℝ)^2≤4*R := by
  dsimp only
  let D := ((A.card+1).choose 2-(A+A).card:ℕ)
  obtain ⟨h,hp,b⟩ := choose_width N D
  have hr : (0:ℝ)<h := by exact_mod_cast hp
  have kp : (0:ℝ)<A.card := by exact_mod_cast card_pos.mpr nonempty
  have reduce (C K : ℝ) (hk : 0≤K)
      (v : C≤K*((N:ℝ)+h)*((h:ℝ)+D)/(h*(A.card:ℝ)^2)) :
      C*(A.card:ℝ)^2 ≤ K*((Real.sqrt N+Real.sqrt D)^2+1) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left b hk)
    rw [←mul_div_assoc,le_div_iff₀ hr]
    have m := (le_div_iff₀ (mul_pos hr (sq_pos_of_pos kp))).mp v
    nlinarith only [m]
  constructor
  · apply reduce _ 2 (by norm_num)
    have v := ENNReal.toReal_mono ENNReal.ofReal_ne_top (finite_transfer A N h hp nonempty sub)
    rw [ENNReal.toReal_ofReal (by positivity)] at v
    exact v
  · exact reduce _ 4 (by norm_num) (finite_C1a A N h hp nonempty sub)

/-- Green's infimum is finite, so its real-valued form in the estimates
retains the literal essential-supremum constant. -/
theorem green_finite : Green35.c ⊤≠⊤ := by
  have b := finite_transfer {1} 1 1 (by decide) (singleton_nonempty _) (by simp)
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top b

#print axioms optimized
#print axioms green_finite
end Erdos840Green35
