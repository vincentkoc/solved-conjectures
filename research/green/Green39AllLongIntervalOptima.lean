import Green39IntervalRigidityCertificate
import Green39LongIntervalScale
import Green39SliceEventDifference
import Green39IntervalExpansionStability

/-! # Exact rigidity for all sufficiently long prime cyclic thickenings at once -/

open Finset Real Filter Topology Green39PrimeAffineThreshold Green39PrimeGapIntensity
open Green39PrimeDirectionTails Green39ProgressionErosion Green39ProgressionMinima
open Green39UnrestrictedIntervalExpansion Green39HalfLengthTest Green39IntervalRigidityCertificate
open Green39IndependentSliceProbability
open scoped Pointwise Classical

namespace Green39AllLongIntervalOptima

local instance (p : Prime) : Fact p.val.Prime := ⟨p.property⟩

def rigid (p : Prime) (ratio : ℝ) (A : Finset (ZMod p.val)) : Prop :=
  let _ : Fact p.val.Prime := ⟨p.property⟩
  ∀ L : ℕ,ratio*(K p:ℝ) ≤ L →
    leastExpansion A L=min p.val (leastAP A+(L-1)) ∧
    ∀ (T : Finset (ZMod p.val)) (d : ZMod p.val), d≠0 → A+T=univ → T+interval d L≠univ →
      (T+interval d L).card=leastExpansion A L →
      (ends (T+interval d L) d).card=1 ∧
      (erosion (T+interval d L) d L).card=leastAP A ∧
      ∃ z : ZMod p.val,erosion (T+interval d L) d L=(interval (-d) (leastAP A)).image (fun x => z+x)

noncomputable def probability (ratio : ℝ) (p : Prime) : ℝ := chance (rigid p ratio) (K p)

private theorem good {ratio b c : ℝ} (one : 1 < ratio) (slack : 1+c-b < ratio) :
    ∀ᶠ p : Prime in atTop, ∀ A : Finset (ZMod p.val),
      Green39AdaptiveDirectionEvent.wins (p:=p.val) (width 1 c p) A →
      ¬Green39AllIntervalThickenings.wins (half (K p)) (width 1 b p) A → rigid p ratio A := by
  filter_upwards [Green39LongIntervalScale.separate one slack] with p scale A ap upper
  let _ : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨d,nz,full⟩ := ap
  have ne : A.Nonempty := by
    by_contra! empty;rw [empty,empty_add] at full;exact univ_nonempty.ne_empty full.symm
  have eq : Green39DirectedGapMarks.progression d (width 1 c p)=interval d (width 1 c p) := by
    unfold Green39DirectedGapMarks.progression interval
    apply image_congr
    intro j _
    change d*(j:ZMod p.val)=j • d
    rw [nsmul_eq_mul,mul_comm]
  have ma := ap_le (show covers A (width 1 c p) from ⟨d,nz,eq ▸ full⟩)
  let s := half (K p)
  have sp : 0 < s := by dsimp [s,half];omega
  have hl : width 1 b p < leastExpansion A s := by
    by_contra! fail
    obtain ⟨e,nze,T,hit,dim⟩ := expansion_optimal A ne s
    exact upper ⟨e,nze,T,hit,dim.le.trans fail⟩
  intro L long
  obtain ⟨sL,cut⟩ := scale L long
  have room : leastAP A+2*s ≤ leastExpansion A s+L := by change width 1 c p+2*s ≤ width 1 b p+L at cut;omega
  exact ⟨exact_minimum A ne sp sL room,fun T e nz full proper minimum =>
    optimizer A T ne nz sp sL room full proper minimum⟩

theorem all_lengths {ratio : ℝ} (long : 1+log 3072 < ratio) :
    Tendsto (probability ratio) atTop (𝓝 1) := by
  obtain ⟨b,c,low,high,one,slack⟩ := Green39LongIntervalScale.offsets long
  have positive := (Green39AdaptiveProgressionThreshold.critical_upper high).1
  let n := fun p : Prime => half (K p)
  have scale : ∀ᶠ p : Prime in atTop, 0 < n p ∧ 1/2 ≤ Green39GapWindowScale.density 1 (K p)*((n p-1:ℕ):ℝ) := by
    filter_upwards [sample_top.eventually_ge_atTop (1:ℕ)] with p kp
    exact ⟨by dsimp [n,half];omega,cost (by omega)⟩
  have lower := positive.sub (lower_test low n scale)
  simp only [sub_zero] at lower
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds
  · filter_upwards [good one slack] with p transfer
    let _ : Fact p.val.Prime := ⟨p.property⟩
    have h := Green39SliceEventDifference.compare (K p) (Green39AdaptiveDirectionEvent.wins (p:=p.val) (width 1 c p))
      (Green39AllIntervalThickenings.wins (p:=p.val) (n p) (width 1 b p)) (rigid p ratio) transfer
    change chance (Green39AdaptiveDirectionEvent.wins (p:=p.val) (width 1 c p)) (K p)-
      chance (Green39AllIntervalThickenings.wins (p:=p.val) (n p) (width 1 b p)) (K p) ≤ chance (rigid p ratio) (K p)
    linarith only [h]
  · filter_upwards with p
    have fit : K p ≤ Fintype.card (ZMod p.val) := by rw [ZMod.card];exact Nat.sqrt_le_self _
    have pair := Green39SharpAffineHoles.complement_chance fit (rigid p ratio)
    have pos : 0 ≤ chance (fun A => ¬rigid p ratio A) (K p) := by unfold chance;positivity
    unfold probability;linarith only [pair,pos]

theorem ten : Tendsto (probability 10) atTop (𝓝 1) := by
  apply all_lengths
  have h := log_le_log (by norm_num : 0 < (3072:ℝ)) (by norm_num : (3072:ℝ) ≤ 2^12)
  rw [log_pow] at h
  norm_num1 at h
  linarith only [h,log_two_lt_d9]

#print axioms all_lengths
#print axioms ten

end Green39AllLongIntervalOptima
