import SubprimeTwoRunFinite

/-! Transfer from the rational return matrix to the integral first-row obstruction. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».TwoRun

@[simp] theorem run_value (n : ℕ) : (runFraction n).value = (-1/2:ℚ)^n := by
  simp [runFraction,Fraction.value,div_pow]

@[simp] theorem reciprocal_value (d : ℕ) : (reciprocalFraction d).value = 1/(d:ℚ) := by
  simp [reciprocalFraction,Fraction.value]

theorem exact_block_scale (n p q : ℕ) (hp : p ≠ 0) (hq : q ≠ 0) :
    (exactBlock n p q).scale (exactScale n p q) = block ((-1/2:ℚ)^n) (1/p) (1/q) := by
  have h := blockZ_scale (runFraction n) (reciprocalFraction p) (reciprocalFraction q)
    (pow_ne_zero _ (by decide)) hp hq
  simpa only [exactBlock,exactScale,run_value,reciprocal_value] using h

theorem exact_scale_pos (n p q : ℕ) (hp : 0 < p) (hq : 0 < q) : 0 < exactScale n p q := by
  unfold exactScale scaleZ runFraction reciprocalFraction
  dsimp
  positivity

theorem integral_row (a : Tags) (P : ℕ × ℕ) (hP : 0 < a.p) (hQ : 0 < a.q)
    (hU : 0 < a.u) (hV : 0 < a.v)
    (h : ((block ((-1/2:ℚ)^a.s) (1/a.u) (1/a.v)).comp
      (block ((-1/2:ℚ)^a.t) (1/a.p) (1/a.q))).apply (liftPair P) = liftPair P) :
    (fullScale a - (fullMatrix a).a) * (P.1:ℤ) = (fullMatrix a).b * (P.2:ℤ) := by
  have he : (fullMatrix a).scale (fullScale a) = (block ((-1/2:ℚ)^a.s) (1/a.u) (1/a.v)).comp
      (block ((-1/2:ℚ)^a.t) (1/a.p) (1/a.q)) := by
    unfold fullMatrix fullScale; push_cast
    rw [ZPair.scale_comp,exact_block_scale _ _ _ hU.ne' hV.ne',exact_block_scale _ _ _ hP.ne' hQ.ne']
  have hd : (fullScale a:ℚ) ≠ 0 := by
    exact_mod_cast (mul_pos (exact_scale_pos _ _ _ hU hV) (exact_scale_pos _ _ _ hP hQ)).ne'
  rw [← he] at h
  have hh := congrArg Prod.fst h
  change (fullMatrix a).a / (fullScale a:ℚ) * P.1 + (fullMatrix a).b / (fullScale a:ℚ) * P.2 = P.1 at hh
  field_simp [hd] at hh
  have eq : ((fullScale a:ℚ) - (fullMatrix a).a) * P.1 = (fullMatrix a).b * P.2 := by
    linear_combination -hh
  exact_mod_cast eq

end Arxiv.«1207.5099».TwoRun

#print axioms Arxiv.«1207.5099».TwoRun.integral_row
