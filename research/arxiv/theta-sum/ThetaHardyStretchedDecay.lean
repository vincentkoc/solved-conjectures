import ThetaHardyInvariantFrequency
import ThetaHardyFrequencyPrimeLower
import ThetaHardyDampingSelection

/-! Stretched exponential decay of the Hardy mark under any law invariant in all sufficiently large prime coordinates. -/
noncomputable section
open MeasureTheory Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyStretchedDecay
open ThetaHardyFrequencyPrimeCount ThetaHardyFrequencyWindow ThetaHardyDampingSelection
open ThetaHardyDivisorMass ThetaHardyFlipTerms ThetaHardyPrimeDamping ThetaHardyIndependentShifts
open ThetaProfiniteUnits ThetaHardyPrimeLinearization ThetaHardyInvariantFrequency

theorem decay {d : ℝ} (hd : 0<d) : ∃ c : ℝ,0<c ∧ ∀ (μ : Measure G) [IsProbabilityMeasure μ] (Q : ℕ),
    (∀ s : List Choice,(∀ v∈s,Q<v.prime) → MeasurePreserving (fun x : G => joint s*x) μ μ) →
    ∀ᶠ t : ℝ in atTop,‖transform μ d t‖≤exp (-c*(t^((1+d)⁻¹)/log t)) := by
  obtain ⟨ρ,P,hρ,hρ₁,hP⟩ := damping hd (minimum_pos d)
  let r := max ρ (1/2:ℝ)
  have rp : 0<r := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_right ..)
  have rl : r<1 := max_lt hρ₁ (by norm_num)
  let rate := -(log r)/2
  have lp : 0<rate := by dsimp [rate];linarith only [log_neg rp rl]
  let W := ∑' z,mass d z
  let K := 16*(r⁻¹)^2*W
  let M (t : ℝ) := (count d t:ℝ)
  have rat : Tendsto (fun t => M t/t) atTop (𝓝 0) := relative hd
  have sk := (rat.const_mul K).eventually_le_const (by simpa using lp : K*0<rate)
  have sb := (rat.const_mul (2*r⁻¹)).eventually_le_const (by simp : 2*r⁻¹*0<(1/2:ℝ))
  refine ⟨rate*log 2,mul_pos lp (log_pos (by norm_num)),?_⟩
  intro μ inst Q fix
  filter_upwards [sk,sb,ThetaHardyFrequencyPrimeLower.lower hd,(grows hd).eventually_ge_atTop (max Q P),
    eventually_gt_atTop (1:ℝ)] with t low small card cutoff ht
  have tp : 0<t := by linarith
  let m := count d t
  obtain ⟨l,len,nd,sel⟩ := select (radius d t) m le_rfl
  have bands (p : Prime) (hp : p∈l) := window hd ht.le (sel p hp).1.le (sel p hp).2
  have damp (x : G) (p : Prime) (hp : p∈l) :
      ‖single (fun c => wave (t*displacement d x c)) p‖≤r :=
    (hP p.1 ((le_max_right Q P).trans (cutoff.trans (sel p hp).1.le)) p.2 t (bands p hp).1 (bands p hp).2.1 x).trans (le_max_left ..)
  have F (s : List Choice) (id : s.map Choice.prime=l.map Subtype.val) :
      MeasurePreserving (fun x : G => joint s*x) μ μ := by
    apply fix
    intro v hv
    have h : v.prime∈l.map Subtype.val := id ▸ List.mem_map_of_mem hv
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp h
    exact eq ▸ ((le_max_left Q P).trans cutoff).trans_lt (sel p hp).1
  have budget : (l.length:ℝ)*(2*r⁻¹*(1/t))≤1/2 := by
    rw [len];change M t*(2*r⁻¹*(1/t))≤_
    change 2*r⁻¹*(M t/t)≤1/2 at small
    exact (show M t*(2*r⁻¹*(1/t))=2*r⁻¹*(M t/t) by ring).trans_le small
  have H := ThetaHardyInvariantFrequency.bound μ hd tp.le rp rl.le (one_div_nonneg.mpr tp.le) l nd
    (fun p hp => (bands p hp).2.2) budget F damp
  rw [len] at H
  apply H.trans
  rw [show r^m=exp ((m:ℝ)*log r) by rw [Real.exp_nat_mul,exp_log rp],←exp_add]
  apply exp_le_exp.mpr
  change K*(M t/t)≤rate at low
  have e : M t*log r+(2*t)*(2*(M t*(2*r⁻¹*(1/t)))^2)*W=M t*(log r+K*(M t/t)) := by dsimp only [K];field_simp;ring
  change M t*log r+(2*t)*(2*(M t*(2*r⁻¹*(1/t)))^2)*W≤_
  rw [e]
  have mm : 0≤M t := Nat.cast_nonneg _
  have neg : log r+K*(M t/t)≤ -rate := by dsimp only [rate] at *;linarith only [low]
  have lo : log 2*(t^((1+d)⁻¹)/log t)≤M t := by simpa only [mul_div_assoc] using card
  nlinarith only [mul_le_mul_of_nonneg_left neg mm,mul_le_mul_of_nonneg_left lo lp.le]

#print axioms decay
end Arxiv.«2501.03234».ThetaHardyStretchedDecay
