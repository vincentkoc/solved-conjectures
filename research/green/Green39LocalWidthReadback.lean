import Green39AdaptiveFractionCost
import Green39IntervalReserveScale

/-! # A positive fraction of critical offsets is necessary even after observing the sample -/

open Finset Filter Real Green39AdaptiveFractionCost Green39LocalizedCouponExponent
open Green39IndependentSliceProbability Green39LocalizedCoverTransport Green39ContainedSampleRooting
open Green39TranslationRooting Green39DirectedGapMarks
open scoped Classical Topology Pointwise

namespace Green39LocalWidthReadback

noncomputable def fraction (c : ℝ) : ℝ := intensity c/(4*(1+intensity c)*log 2)

theorem fraction_pos (c : ℝ) : 0 < fraction c := by
  have := positive c
  have hl : 0 < log 2 := log_pos (by norm_num)
  unfold fraction
  positivity

noncomputable def quotas (t : ℝ) (k : ℕ) : ℕ := ⌈t*log k⌉₊

theorem quotas_limit (k : ℕ → ℕ) (grow : Tendsto k atTop atTop) (t : ℝ) (tn : 0 ≤ t) :
    Tendsto (fun u => (quotas t (k u):ℝ)/log (k u)) atTop (𝓝 t) := by
  have logs := Green39CouponWindowScale.log_top.comp grow
  have hi := (tendsto_const_nhds (x:=t)).add ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop logs)
  rw [add_zero] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
  · filter_upwards [logs.eventually_gt_atTop 0] with u hl
    exact (le_div_iff₀ hl).mpr (Nat.le_ceil _)
  · filter_upwards [logs.eventually_gt_atTop 0] with u hl
    change 0 < log (k u) at hl
    have ce := Nat.ceil_lt_add_one (mul_nonneg tn hl.le)
    apply (div_le_iff₀ hl).mpr
    unfold quotas
    simp only [Function.comp_apply,add_mul,div_mul_cancel₀ _ hl.ne']
    exact ce.le

def small {p : ℕ} [NeZero p] (m : ℕ) (bound : ℝ) (A : Finset (ZMod p)) : Prop :=
  ∃ (z : ZMod p) (T : Finset (ZMod p)), T ⊆ shift z (progression 1 m) ∧ (T.card:ℝ) ≤ bound ∧ A+T=univ

theorem positive_fraction (p m : ℕ → ℕ) [∀ u, NeZero (p u)] (grow : Tendsto p atTop atTop)
    (c : ℝ) (cn : 0 ≤ c) (width : ∀ᶠ u in atTop, (m u:ℝ)/(p u).sqrt-log ((p u).sqrt) ≤ c) :
    Tendsto (fun u => chance (small (p:=p u) (m u) (fraction c*(p u).sqrt*log ((p u).sqrt))) (p u).sqrt)
      atTop (𝓝 0) := by
  let k := fun u => (p u).sqrt
  let M := fun u => Green39PackedTemplateEquivalence.cap c (k u)
  let t := fraction c
  have kg := Green39AdaptiveAffineHoles.sqrt_top.comp grow
  have kt : Tendsto (fun u => (k u:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp kg
  have sq : ∀ᶠ u in atTop, (k u)^2 ≤ p u ∧ p u < (k u+1)^2 :=
    Eventually.of_forall fun u => ⟨Nat.sqrt_le' _,Nat.lt_succ_sqrt' _⟩
  have hl : 0 < log 2 := log_pos (by norm_num)
  have ip := positive c
  have cut : t*log 2 < intensity c/(2*(1+intensity c)) := by
    dsimp [t,fraction]
    have h : 0 < 1+intensity c := by linarith
    field_simp
    linarith
  have lim := budget p k M (fun u => quotas t (k u)) kg sq
    (Green39PackedTemplateEquivalence.cap_center k c cn kg) (quotas_limit k kg t (fraction_pos c).le) cut
  apply squeeze_zero' (Eventually.of_forall fun _ => by unfold chance;positivity) _ lim
  filter_upwards [width,kt.eventually_gt_atTop 0] with u hm kp
  change (m u:ℝ)/k u-log (k u) ≤ c at hm
  have le := (div_le_iff₀ kp).mp (sub_le_iff_le_add.mp hm)
  have ce := Nat.le_ceil ((k u:ℝ)*(log (k u)+c))
  have cast : (m u:ℝ) ≤ (⌈(k u:ℝ)*(log (k u)+c)⌉₊:ℕ) := by linarith only [ce,le]
  have n : m u ≤ ⌈(k u:ℝ)*(log (k u)+c)⌉₊ := by exact_mod_cast cast
  have fit : m u ≤ M u := by dsimp [M,Green39PackedTemplateEquivalence.cap];omega
  refine (Green39TypicalDifferenceSet.chance_mono (Q:=movable (p:=p u) (m u) (quotas t (k u)*k u)) (k u) ?_).trans
    (monotone fit le_rfl _)
  rintro A ⟨z,T,sub,size,cover⟩
  refine ⟨z,T,sub,?_,cover⟩
  have cap := mul_le_mul_of_nonneg_right (Nat.le_ceil (t*log (k u))) kp.le
  have val : (T.card:ℝ) ≤ (quotas t (k u):ℝ)*k u := by
    change (T.card:ℝ) ≤ t*k u*log (k u) at size
    dsimp [quotas]
    linarith only [cap,size]
  exact_mod_cast val

#print axioms fraction_pos
#print axioms quotas_limit
#print axioms positive_fraction

end Green39LocalWidthReadback
