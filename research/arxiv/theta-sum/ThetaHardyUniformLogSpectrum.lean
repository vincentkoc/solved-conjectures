import ThetaHardyUniformHeightProfile
import ThetaHardyPowerHeightLaw

/-! Signed mass of all real height intervals in the original Hardy rows, including their complement in S. -/
noncomputable section
open Real Finset Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyUniformLogSpectrum
open ThetaHardyThresholdSandwich ThetaHardySignedTailApproximation ThetaHardyPrimeExceptionFilter
open ThetaHardyPowerHeightBands (band)

def slice (p : ℕ) (y z : ℝ) := signedRows p ((ThetaSignedRowRemainder.evenRows p).filter
  fun h => y < |(S' h p : ℝ)| ∧ |(S' h p : ℝ)| ≤ z)

lemma split (p : ℕ) {y z : ℝ} (h : y≤z) :
    slice p y z+signedRows p (above p z)=signedRows p (above p y) := by
  have d := ThetaHardyPowerHeightBands.decompose p (u:=0) (v:=0) (s:=y) (t:=z) (by simpa using h)
  simpa only [slice,band,ThetaHardyPowerHeightSplit.upper,Real.rpow_zero,mul_one] using d

def exceptional (a b ε : ℝ) (p : ℕ) := ∃ y z : ℝ,
  a*√(p:ℝ)≤y ∧ y≤z ∧ z≤b*p ∧
    (ε≤|slice p y z/((p:ℝ)*log p)-log (z/y)/(2*log p)| ∨
     ε≤|((S p:ℝ)-slice p y z)/((p:ℝ)*log p)-(1/2-log (z/y)/(2*log p))|)

theorem original {a b ε : ℝ} (ha : 0<a) (hb : 0<b) (he : 0<ε) :
    thin (exceptional a b ε) := by
  have small : 0<ε/4 := by positivity
  have good : ∀ᶠ p : ℕ in primes,¬ThetaHardyUniformHeightProfile.exceptional a b (ε/4) p :=
    show thin (fun p => ¬¬ThetaHardyUniformHeightProfile.exceptional a b (ε/4) p) from
      mono (ThetaHardyUniformHeightProfile.original ha hb small) (fun _ _ h => Classical.not_not.mp h)
  have total := Metric.tendsto_nhds.mp ThetaHardyBandLocalization.total _ small
  have ok : ∀ᶠ p : ℕ in primes,¬exceptional a b ε p := by
    filter_upwards [good,total,odd] with p g Sg pr
    rintro ⟨y,z,ly,yz,zh,wrong⟩
    have pp := (Nat.cast_pos.mpr pr.1.pos : (0:ℝ)<p)
    have yp := (mul_pos ha (sqrt_pos.mpr pp)).trans_le ly
    have zp := yp.trans_le yz
    have Y := lt_of_not_ge (fun h => g ⟨y,ly,yz.trans zh,h⟩)
    have Z := lt_of_not_ge (fun h => g ⟨z,ly.trans yz,zh,h⟩)
    have err : slice p y z/((p:ℝ)*log p)-log (z/y)/(2*log p)=
        ThetaHardyUniformMiddleLaw.residual p y-ThetaHardyUniformMiddleLaw.residual p z := by
      rw [show slice p y z=signedRows p (above p y)-signedRows p (above p z) by linarith only [split p yz]]
      unfold ThetaHardyUniformMiddleLaw.residual
      rw [log_div zp.ne' yp.ne',log_div pp.ne' yp.ne',log_div pp.ne' zp.ne']
      ring
    have complement : ((S p:ℝ)-slice p y z)/((p:ℝ)*log p)-(1/2-log (z/y)/(2*log p))=
        ((S p:ℝ)/((p:ℝ)*log p)-1/2)-(slice p y z/((p:ℝ)*log p)-log (z/y)/(2*log p)) := by ring
    rw [Real.dist_eq] at Sg
    rw [abs_lt] at Y Z Sg
    rcases wrong with w|w
    · rw [err,le_abs] at w
      rcases w with w|w <;> linarith
    · rw [complement,err,le_abs] at w
      rcases w with w|w <;> linarith
  exact mono (show thin (fun p => ¬¬exceptional a b ε p) from ok) (fun _ _ h => not_not_intro h)

/-- A single quantitative exceptional set covers every pair of exponents, even when the endpoints depend on the prime. -/
theorem exponents {ε : ℝ} (he : 0<ε) : thin (fun p => ∃ u v : ℝ,
    1/2≤u ∧ u≤v ∧ v≤1 ∧
    (ε≤|slice p ((p:ℝ)^u) ((p:ℝ)^v)/((p:ℝ)*log p)-(v-u)/2| ∨
     ε≤|((S p:ℝ)-slice p ((p:ℝ)^u) ((p:ℝ)^v))/((p:ℝ)*log p)-(1-(v-u))/2|)) := by
  apply mono (original (a:=1) (b:=1) (by norm_num) (by norm_num) he)
  intro p pr
  rintro ⟨u,v,h,uv,v₁,w⟩
  have pp := (Nat.cast_pos.mpr pr.pos : (0:ℝ)<p)
  have big := (show (1:ℝ)<p by exact_mod_cast pr.one_lt)
  refine ⟨(p:ℝ)^u,(p:ℝ)^v,?_,rpow_le_rpow_of_exponent_le big.le uv,?_,?_⟩
  · simpa only [one_mul,sqrt_eq_rpow] using rpow_le_rpow_of_exponent_le big.le h
  · simpa only [one_mul,rpow_one] using rpow_le_rpow_of_exponent_le big.le v₁
  · have l : log ((p:ℝ)^v/(p:ℝ)^u)/(2*log p)=(v-u)/2 := by
      rw [log_div (rpow_pos_of_pos pp _).ne' (rpow_pos_of_pos pp _).ne',log_rpow pp,log_rpow pp]
      field_simp [(log_pos big).ne']
    rwa [l,show (1:ℝ)/2-(v-u)/2=(1-(v-u))/2 by ring]

theorem progression {a b ε : ℝ} (ha : 0<a) (hb : 0<b) (he : 0<ε) :
    Summable (ThetaPrimeProgressions.primeRecip (exceptional a b ε)) ∧
    ∀ (q : ℕ) [NeZero q] (r : ZMod q),IsUnit r → ¬Summable
      (ThetaPrimeProgressions.primeRecip (fun p => (p:ZMod q)=r ∧ ¬exceptional a b ε p)) := by
  have sum := ThetaPrimeProgressions.summable_primeRecip_of_count _ (original ha hb he)
  exact ⟨sum,fun _ _ _ hr => ThetaHardyCentralBand.progression sum hr⟩

end Arxiv.«2501.03234».ThetaHardyUniformLogSpectrum
#print axioms Arxiv.«2501.03234».ThetaHardyUniformLogSpectrum.original
#print axioms Arxiv.«2501.03234».ThetaHardyUniformLogSpectrum.exponents
#print axioms Arxiv.«2501.03234».ThetaHardyUniformLogSpectrum.progression
