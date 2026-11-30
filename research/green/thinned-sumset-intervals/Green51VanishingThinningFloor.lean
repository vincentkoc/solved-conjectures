import Green51ThinningFloorCriterion

/-! # An exact criterion for the minimal subsample density to vanish -/

open scoped Pointwise

open Finset Filter Topology Green53BasisHoles Green51UniformSliceSpectrum
namespace Green51ThinnedSumsetInterval
open scoped Classical Pointwise

noncomputable def floor_scale (n s t : ℕ) : ℝ := min ((t:ℝ)^2/(2:ℝ)^n) ((t:ℝ)/s)

theorem uniform_vanishing (n s t : ℕ→ℕ) (gn : Tendsto n atTop atTop)
    (sizes : ∀ᶠ i in atTop,0<t i ∧ t i≤ s i ∧ s i≤2^(n i))
    (low : Tendsto (fun i => floor_scale (n i) (s i) (t i)) atTop (𝓝 0)) {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ i in atTop,floor_failures (n i) (s i) (t i) ε=∅ := by
  obtain ⟨r,rr⟩ := exists_nat_gt (1/ε)
  have p : 1/(2:ℝ)^r<ε := by
    have grow : (r:ℝ)≤(2:ℝ)^r := by exact_mod_cast (Nat.lt_two_pow_self (n:=r)).le
    have h := (div_lt_iff₀ ep).mp (rr.trans_le grow)
    apply (div_lt_iff₀ (by positivity)).mpr;linarith
  have cut := low.eventually_lt_const (show 0< min ε (1/(2:ℝ)^r) by positivity)
  filter_upwards [sizes,cut,(tendsto_atTop.mp gn) r] with i sz small rn
  apply uniform_small rn sz.2.1 ep p.le
  by_cases first : (t i:ℝ)^2/(2:ℝ)^(n i)≤ε
  · exact Or.inl first
  · right
    have second : (t i:ℝ)/s i<1/(2:ℝ)^r := by
      rcases min_lt_iff.mp small with a|b
      · exact False.elim (first (a.trans_le (min_le_left ..)).le)
      · exact b.trans_le (min_le_right ..)
    have sp : (0:ℝ)< s i := by exact_mod_cast (sz.1.trans_le sz.2.1)
    have c := (div_lt_div_iff₀ sp (show 0<(2:ℝ)^r by positivity)).mp second
    simpa only [one_mul,mul_comm] using (show 2^r*t i≤ s i by
      have lc : (2:ℝ)^r*t i≤ s i := by linarith
      exact_mod_cast lc)

theorem original_iff (n s t : ℕ→ℕ) (gn : Tendsto n atTop atTop)
    (sizes : ∀ᶠ i in atTop,0<t i ∧ t i≤ s i ∧ s i≤2^(n i)) :
    (∀ ε : ℝ, 0<ε → Tendsto (fun i => ((floor_failures (n i) (s i) (t i) ε).card:ℝ)/
        ((2^(n i)).choose (s i):ℝ)) atTop (𝓝 0)) ↔
    Tendsto (fun i => floor_scale (n i) (s i) (t i)) atTop (𝓝 0) := by
  constructor
  · intro law
    apply tendsto_order.mpr
    constructor
    · intro a neg
      exact Eventually.of_forall fun i => neg.trans_le (by unfold floor_scale;positivity)
    · intro δ dp
      let ε := δ^4/(4*(3*δ+1))
      have ep : 0<ε := by dsimp [ε];positivity
      have eq : ε*(3*δ+1)=δ^4/4 := by dsimp [ε];field_simp
      have grow := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1<(2:ℝ))).comp gn
      filter_upwards [sizes,(law ε ep).eventually_lt_const (by norm_num : (0:ℝ)<1/2),
        grow.eventually_gt_atTop (16/δ)] with i sz enough big
      by_contra! far
      have m := far.trans (min_le_left ((t i:ℝ)^2/(2:ℝ)^(n i)) ((t i:ℝ)/s i))
      have h := far.trans (min_le_right ((t i:ℝ)^2/(2:ℝ)^(n i)) ((t i:ℝ)/s i))
      have cap := (le_div_iff₀ (show 0<(2:ℝ)^(n i) by positivity)).mp m
      have sp : (0:ℝ)< s i := by exact_mod_cast sz.1.trans_le sz.2.1
      have share := (le_div_iff₀ sp).mp h
      have tt : 4≤t i := by
        by_contra! bad
        have sm : (t i:ℝ)≤3 := by exact_mod_cast (show t i≤3 by omega)
        change 16/δ<(2:ℝ)^(n i) at big
        have lb := (div_lt_iff₀ dp).mp big
        nlinarith only [pow_le_pow_left₀ (show 0≤(t i:ℝ) by positivity) sm 2,lb,cap]
      have upper := bounded_supply_probability sz.2.2 (tt.trans sz.2.1) dp ep.le sz.1 cap share
      rw [eq] at upper
      have full := fraction_complement sz.2.2 (t i) ε
      have gt' : 1/2<((small_thinnings (n i) (s i) (t i) ε).card:ℝ)/((2^(n i)).choose (s i):ℝ) := by linarith only [full,enough]
      have mult := mul_lt_mul_of_pos_left gt' (pow_pos dp 4)
      linarith only [upper,mult,pow_pos dp 4]
  · intro low ε ep
    apply (tendsto_const_nhds (x:=(0:ℝ))).congr'
    filter_upwards [uniform_vanishing n s t gn sizes low ep] with i empty
    simp [empty]

end Green51ThinnedSumsetInterval

#print axioms Green51ThinnedSumsetInterval.floor_scale
#print axioms Green51ThinnedSumsetInterval.uniform_vanishing
#print axioms Green51ThinnedSumsetInterval.original_iff
