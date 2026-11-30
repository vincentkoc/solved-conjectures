import Green51ExponentialBlockWitness
import Green51DensityBlockSelection

/-! # The square-root logarithmic loss at small exponential rates -/

open scoped Pointwise

open Filter Topology
namespace Green51ExponentialDensityRate

theorem root_charge {h L m : ℝ} (hpos : 0<h) (hu : h≤1) (mp : 0< m) (lp : 0≤L)
    (inverse : Real.log (1/h)≤L) (budget : h*m≤2*L) :
    Real.sqrt (h*Real.log (1/h))*Real.sqrt m≤2*L := by
  have li : 0≤Real.log (1/h) := Real.log_nonneg ((le_div_iff₀ hpos).mpr (by simpa using hu))
  have pr : h*Real.log (1/h)*m≤(2*L)^2 := by
    have pair := mul_le_mul budget inverse li (by positivity)
    nlinarith only [pair,sq_nonneg L]
  rw [←Real.sqrt_mul (mul_nonneg hpos.le li)]
  exact (Real.sqrt_le_left (by positivity)).mpr pr

theorem small_exponential_rates : ∃ c h₀ : ℝ,0<c ∧ 0<h₀ ∧ ∀ h : ℝ,0<h → h<h₀ →
    c*Real.sqrt (h*Real.log (1/h))≤1-dimension_rate h := by
  obtain ⟨c,cp,blocks⟩ := block_rate_gap
  obtain ⟨N,hn⟩ := eventually_atTop.mp blocks
  have grow := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨M,near,two,large⟩ := ((eventually_ge_atTop N).and ((eventually_ge_atTop 2).and (grow.eventually_ge_atTop 1))).exists
  change 1≤Real.log M at large
  have mp : (0:ℝ)<M := by exact_mod_cast (by omega : 0<M)
  have sp : 0<block_slope M := div_pos (by linarith only [large]) mp
  refine ⟨c/2,min 1 (block_slope M),by positivity,lt_min zero_lt_one sp,?_⟩
  intro h hp hh
  obtain ⟨m,greater,lp,lo,hi,inv⟩ := select_block two large hp (hh.trans_le (min_le_right ..))
  have mpos : (0:ℝ)< m := by exact_mod_cast (by omega : 0< m)
  have charge := root_charge hp (hh.le.trans (min_le_left ..)) mpos (by linarith only [lp] : 0≤Real.log m) inv hi
  have pay := hn m (near.trans greater.le) h hp.le lo
  have sum := mul_le_mul_of_nonneg_right charge (Real.sqrt_nonneg m)
  rw [mul_assoc,Real.mul_self_sqrt mpos.le] at sum
  have combined := mul_le_mul_of_nonneg_left sum cp.le
  apply le_of_mul_le_mul_right (a:= (m:ℝ)) _ mpos
  linarith only [pay,combined]

end Green51ExponentialDensityRate

#print axioms Green51ExponentialDensityRate.root_charge
#print axioms Green51ExponentialDensityRate.small_exponential_rates
