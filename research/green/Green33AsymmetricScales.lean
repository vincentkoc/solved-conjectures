import Green33AsymmetricElimination
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The three length scales along a hypothetical sequence below the order gap. -/
namespace Green33AsymmetricGap
open Filter
open scoped Topology
variable {k g u D : ℕ → ℝ} {a : ℝ}

/-- Reflection gives a sublinear unmatched set. The local difference bound
gives a sublinear maximum difference, and full coverage forces the unmatched
set to grow if the normalized order deficit is below two. -/
theorem scales (b : ∀ i, Bounds (k i) (g i) (u i) (D i))
    (upper : ∀ i, g i ≤ a*k i) (small : a<2) (grow : Tendsto k atTop atTop) :
    Tendsto (fun i => u i/k i) atTop (𝓝 0) ∧
    Tendsto (fun i => D i/k i) atTop (𝓝 0) ∧ Tendsto u atTop atTop := by
  have kp i : 0 < k i := by linarith [(b i).labels,(b i).positive]
  have coarse i : g i ≤ 2*k i := (upper i).trans (mul_le_mul_of_nonneg_right small.le (kp i).le)
  have inv (c : ℝ) : Tendsto (fun i => c/k i) atTop (𝓝 0) := tendsto_const_nhds.div_atTop grow
  have powlim : Tendsto (fun i => (k i)^(-((1:ℝ)/6))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp grow
  have ur : Tendsto (fun i => u i/k i) atTop (𝓝 0) := by
    have major := (inv 3).add (powlim.const_mul (5*(3:ℝ)^((5:ℝ)/6)))
    rw [mul_zero,add_zero] at major
    apply squeeze_zero (fun i => div_nonneg (by linarith [(b i).positive]) (kp i).le) _ major
    intro i
    have base : 0 ≤ (g i+k i)/2+1 := by linarith [(b i).budget]
    have cap : (g i+k i)/2+1 ≤ 3*k i := by linarith [coarse i,(b i).positive,(b i).labels]
    have h := Real.rpow_le_rpow base cap (by norm_num : 0≤(5:ℝ)/6)
    rw [Real.mul_rpow (by norm_num) (kp i).le] at h
    have bound := div_le_div_of_nonneg_right (show u i≤3+5*((3:ℝ)^((5:ℝ)/6)*(k i)^((5:ℝ)/6)) by linarith [(b i).reflected,h]) (kp i).le
    change u i/k i ≤ 3/k i+(5*(3:ℝ)^((5:ℝ)/6))*(k i)^(-((1:ℝ)/6))
    rw [show -((1:ℝ)/6)=(5:ℝ)/6-1 by norm_num,Real.rpow_sub_one (kp i).ne']
    calc
      u i/k i ≤ _ := bound
      _ = _ := by ring
  have dr : Tendsto (fun i => D i/k i) atTop (𝓝 0) := by
    have major := (inv 12).sqrt
    rw [Real.sqrt_zero] at major
    apply squeeze_zero (fun i => div_nonneg (b i).d_nonneg (kp i).le) _ major
    intro i
    have z : (D i)^2 ≤ 12*k i := by
      nlinarith only [(b i).localized,coarse i,(b i).labels,(b i).d_size,(b i).positive]
    change D i/k i ≤ Real.sqrt (12/k i)
    apply Real.le_sqrt_of_sq_le
    rw [div_pow,div_le_div_iff₀ (sq_pos_of_pos (kp i)) (kp i)]
    nlinarith only [mul_le_mul_of_nonneg_right z (kp i).le]
  refine ⟨ur,dr,tendsto_atTop.mpr fun m => ?_⟩
  let L := max 1 m
  have lp : 0 ≤ L := by dsimp [L];positivity
  have e := (((dr.const_mul 2).add (inv 5)).mul_const (L^2)).add (inv 2)
  norm_num at e
  filter_upwards [e.eventually_lt_const (show 0<2-a by linarith)] with i hi
  by_contra! h
  have ul : u i ≤ L := h.le.trans (le_max_right ..)
  have z := div_le_div_of_nonneg_right ((b i).core.trans
    (show g i+(2*D i+5)*(u i)^2+2 ≤ a*k i+(2*D i+5)*(u i)^2+2 by linarith [upper i])) (kp i).le
  have key : 2*u i ≤ a+(2*(D i/k i)+5/k i)*(u i)^2+2/k i := by
    calc
      2*u i = 2*k i*u i/k i := by field_simp [(kp i).ne']
      _ ≤ _ := z
      _ = _ := by field_simp [(kp i).ne'] <;> ring
  have cap := mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [(b i).positive]) ul)
    (show 0≤2*(D i/k i)+5/k i by have := (b i).d_nonneg;have := kp i;positivity)
  change (2*(D i/k i)+5/k i)*L^2+2/k i < 2-a at hi
  linarith only [hi,key,cap,(b i).positive]

theorem polynomial_limit (b : ∀ i, Bounds (k i) (g i) (u i) (D i))
    (upper : ∀ i, g i ≤ a*k i) (an : 0≤a) (small : a<2) (grow : Tendsto k atTop atTop) :
    2+3*a-4*a^2 ≤ 0 := by
  obtain ⟨ur,dr,ug⟩ := scales b upper small grow
  have ik (c : ℝ) : Tendsto (fun i => c/k i) atTop (𝓝 0) := tendsto_const_nhds.div_atTop grow
  have iu (c : ℝ) : Tendsto (fun i => c/u i) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ug
  have x := ((((iu a).add (ur.const_mul 5)).add ((ik 2).div_atTop ug)).div_const 2).add
    (((dr.add ur).add (ik 2)).const_mul 2)
  have y := ((ur.add (ik 3)).add (iu a)).add ((ur.add (ik 2)).const_mul 3)
  have lim := (x.const_mul a).add (y.const_mul (1+2*a))
  norm_num at lim
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds lim (fun i => eliminate (b i) an (upper i))

#print axioms scales
#print axioms polynomial_limit
end Green33AsymmetricGap
