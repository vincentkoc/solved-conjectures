import Green39CriticalCosetRates
import Green39TerminalStationaryMinimum
import Green39SimultaneousOrderProfile

/-! # Leading coefficient one simultaneously at all large orders when a suitable period is available -/

open Filter Topology Real Finset Green39ListExpansionMinimum Green39TerminalStationaryMinimum
open Green39SimultaneousOrderProfile Green39IndependentSliceProbability Green39FullCoverPeriods
open scoped Classical Pointwise

namespace Green39CriticalPeriodProfile

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

def deviates (ε : ℝ) (k h : ℕ) (A : Finset G) : Prop :=
  ∃ r ≥ h, ε≤|(minimum k r A:ℝ)/(k*log k)-1|

theorem deterministic {A T : Finset G} {k h : ℕ} {ε e : ℝ}
    (fit : k ≤ Fintype.card G) (amp : 0 < (k:ℝ)*log k) (ep : 0 < e) (margin : 4*e ≤ ε)
    (good : within e h k A) (cov : A+T=univ) (period : k ≤ Nat.card (periods T))
    (cap : (T.card:ℝ) ≤ (1+3*e+ε/4)*((k:ℝ)*log k))
    (strict : 3*e+ε/4 < ε) : ¬deviates ε k h A := by
  rintro ⟨r,hr,bad⟩
  have ne : A.Nonempty := by
    by_contra! empty
    have yes : (0:G)∈A+T := cov.symm ▸ mem_univ _
    simp [empty] at yes
  have cost := (minimum_le (r:=r) ne fit).trans (le_of_stationary (show stationary k T.card A from ⟨T,cov,period,le_rfl⟩))
  have low := (good r hr).1
  apply (not_lt_of_ge bad)
  apply abs_lt.mpr
  constructor
  · have lower : (1-ε)*(k*log k) < minimum k r A := by
      apply lt_of_le_of_lt _ low
      nlinarith only [mul_le_mul_of_nonneg_right (show e ≤ ε by linarith only [margin,ep]) amp.le]
    linarith only [(lt_div_iff₀ amp).mpr lower]
  · have upper : (minimum k r A:ℝ) < (1+ε)*(k*log k) := by
      apply (show (minimum k r A:ℝ) ≤ T.card by exact_mod_cast cost).trans_lt
      exact cap.trans_lt (mul_lt_mul_of_pos_right (by linarith only [strict]) amp)
    linarith only [(div_lt_iff₀ amp).mpr upper]

set_option maxHeartbeats 400000 in
theorem law {ε η : ℝ} (εp : 0 < ε) (ηp : 0 < η) :
    ∃ h : ℕ,0 < h ∧ ∀ᶠ k : ℕ in atTop,
      ∀ (G : Type*) [Fintype G] [AddCommGroup G] [DecidableEq G],(Fintype.card G).sqrt=k →
        (∃ H : AddSubgroup G,k ≤ Nat.card H ∧ (Nat.card H:ℝ) ≤ (ε/4)*k*log k) →
        chance (deviates (G:=G) ε k h) k < η := by
  let e := min (ε/8) (1/8:ℝ)
  have ep : 0 < e := lt_min (by positivity) (by norm_num)
  have es : e < 1 := (min_le_right ..).trans_lt (by norm_num)
  have save : e ≤ ε/8 := min_le_left ..
  obtain ⟨h,hp,profile⟩ := uniform_profiles ep es (half_pos ηp)
  have templates := Green39CriticalCosetRates.upper_rate (a:=1+e) (b:=1+2*e) (by linarith) (by linarith)
  have top := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have rate : Tendsto (fun k : ℕ => exp (-((1+e)-1)*log k)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (top.const_mul_atTop_of_neg (by linarith))
  have rate' : Tendsto (fun k : ℕ => 4*exp (-((1+e)-1)*log k)) atTop (𝓝 0) := by simpa using rate.const_mul 4
  refine ⟨h,hp,?_⟩
  filter_upwards [profile,templates,rate'.eventually_lt_const (half_pos ηp),
    top.eventually_ge_atTop (1/e),top.eventually_ge_atTop (1:ℝ),eventually_ge_atTop (1:ℕ)]
    with k prof temp rare large zz kp
  intro G _ _ dec eq period
  have same : dec=(fun x y : G => Classical.propDecidable (x=y)) := Subsingleton.elim _ _
  subst dec
  obtain ⟨H,kh,small⟩ := period
  obtain ⟨T,sub,sz,fail⟩ := temp G eq H kh
  have per := kh.trans (Nat.card_le_card_of_injective (AddSubgroup.inclusion sub) (AddSubgroup.inclusion_injective _))
  have fit : k ≤ Fintype.card G := eq ▸ Nat.sqrt_le_self _
  have ko : (1:ℝ) ≤ k := by exact_mod_cast kp
  have kr : (0:ℝ) < k := zero_lt_one.trans_le ko
  have zr : 0 < log (k:ℝ) := zero_lt_one.trans_le zz
  have head := (div_le_iff₀ ep).mp large
  change 1 ≤ log (k:ℝ)*e at head
  have space : 1 ≤ e*(k*log k) := by nlinarith only [head,mul_le_mul_of_nonneg_left ko (mul_nonneg zr.le ep.le)]
  have ceiling := Nat.ceil_lt_add_one (show 0 ≤ (1+2*e)*k*log k by positivity)
  have cardT : (T.card:ℝ) ≤ (1+3*e+ε/4)*(k*log k) := by
    have lt : (T.card:ℝ) < (⌈(1+2*e)*k*log k⌉₊:ℝ)+Nat.card H := by exact_mod_cast sz
    linarith only [lt,ceiling,small,space]
  have inclusion : chance (deviates (G:=G) ε k h) k ≤ chance (fun A => ¬within e h k A ∨ A+T≠univ) k := by
    apply Green39TypicalDifferenceSet.chance_mono
    intro A bad
    by_contra! regular
    exact deterministic fit (mul_pos kr zr) ep (by linarith only [save,εp]) regular.1 regular.2
      per cardT (by linarith only [save,εp]) bad
  apply inclusion.trans_lt
  apply (Green39SharpAffineHoles.chance_or ..).trans_lt
  linarith only [prof G eq,fail.trans_lt rare]

#print axioms deterministic
#print axioms law

end Green39CriticalPeriodProfile
