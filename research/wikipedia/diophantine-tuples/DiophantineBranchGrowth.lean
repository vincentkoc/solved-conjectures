import DiophantinePellBranches

/-! # Growth on a fixed pair's Pell branches -/

namespace DiophantineTuple.RegularDescent

noncomputable def multiplier (a b : ℕ) : ℝ :=
  1+2*(a:ℝ)*b+2*Real.sqrt ((a:ℝ)*b+1)*Real.sqrt ((a:ℝ)*b)

theorem multiplier_gt_one {a b : ℕ} (ha : 0<a) (hb : 0<b) : 1 < multiplier a b := by
  unfold multiplier
  have h : 0 < (a:ℝ)*b := by positivity
  have z : 0 ≤ 2*Real.sqrt ((a:ℝ)*b+1)*Real.sqrt ((a:ℝ)*b) := by positivity
  nlinarith

/-- Uniform additive error in the multiplicative growth step. -/
theorem affine_step {a b c : ℕ} (ha : 0<a) (hb : 0<b) (hab : IsSquare (a*b+1))
    (hc : Compatible a b c) :
    multiplier a b * c + (a+b:ℕ) ≤ (regularExtension a b c : ℝ) ∧
      (regularExtension a b c : ℝ) ≤ multiplier a b * c + (a+b:ℕ) + multiplier a b := by
  obtain ⟨r,hr'⟩ := hab
  obtain ⟨⟨s,hs'⟩,⟨t,ht'⟩⟩ := hc
  have hr : r^2=a*b+1 := by simpa [pow_two] using hr'.symm
  have hs : s^2=a*c+1 := by simpa [pow_two] using hs'.symm
  have ht : t^2=b*c+1 := by simpa [pow_two] using ht'.symm
  have hR : (r:ℝ)^2=(a:ℝ)*b+1 := by exact_mod_cast hr
  have hS : (s:ℝ)^2=(a:ℝ)*c+1 := by exact_mod_cast hs
  have hT : (t:ℝ)^2=(b:ℝ)*c+1 := by exact_mod_cast ht
  have hr0 : Real.sqrt ((a:ℝ)*b+1) = r := by rw [← hR,Real.sqrt_sq (Nat.cast_nonneg _)]
  let w := Real.sqrt ((a:ℝ)*b)
  have hw : w^2=(a:ℝ)*b := Real.sq_sqrt (by positivity)
  have hw0 : 0≤w := Real.sqrt_nonneg _
  have hst : ((s:ℝ)*t)^2=((a:ℝ)*c+1)*((b:ℝ)*c+1) := by rw [mul_pow,hS,hT]
  have hlo : w*c ≤ (s:ℝ)*t := by
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
    rw [mul_pow,hw,hst]
    nlinarith only [mul_nonneg (Nat.cast_nonneg a : 0≤(a:ℝ)) (Nat.cast_nonneg c),mul_nonneg (Nat.cast_nonneg b : 0≤(b:ℝ)) (Nat.cast_nonneg c)]
  have hhi : (s:ℝ)*t ≤ w*(c+1) := by
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
    rw [hst,mul_pow,hw]
    have ha1 : (1:ℝ) ≤ a := by exact_mod_cast ha
    have hb1 : (1:ℝ) ≤ b := by exact_mod_cast hb
    calc
      _ ≤ ((a:ℝ)*(c+1))*((b:ℝ)*(c+1)) := by
        gcongr <;> nlinarith
      _ = _ := by ring
  rw [regular_value hr hs ht]
  push_cast
  unfold multiplier
  rw [hr0]
  change w * _ ≤ _ at hlo
  have hL := mul_le_mul_of_nonneg_left hlo (show 0 ≤ 2*(r:ℝ) by positivity)
  have hU := mul_le_mul_of_nonneg_left hhi (show 0 ≤ 2*(r:ℝ) by positivity)
  change 0 ≤ Real.sqrt ((a:ℝ)*b) at hw0
  dsimp only [w] at hL hU
  constructor <;> nlinarith only [hL,hU,mul_nonneg (Nat.cast_nonneg a : 0≤(a:ℝ)) (Nat.cast_nonneg b)]

end DiophantineTuple.RegularDescent
#print axioms DiophantineTuple.RegularDescent.multiplier_gt_one
#print axioms DiophantineTuple.RegularDescent.affine_step
