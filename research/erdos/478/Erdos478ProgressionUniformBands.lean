import Erdos478ConditionalPolynomialTests
import Erdos478CyclotomicGapSelection

/-! Uniformity in the conditioning event comes before the limit
in the ordinary prime cutoff. -/
namespace Erdos478.SolvableConditioning
open Filter Finset Topology GapDensity GapSieve GapBands Proportional BandWeights PrimeLengthSieve StoppedGaps
open scoped Classical
noncomputable section

theorem relative_tilt_band (pit : DegreeOnePrimeIdealTheorem) (mass : countingInput digitCertified 1)
    {H : ℕ → ℕ} {L b A t : ℝ} (hL : 1<L) (hw : Tendsto (fun K : ℕ => (H K:ℝ)/K) atTop (𝓝 L))
    (ht : 0≤t) (pA : 0<A) (hA : A < tiltRate (b/(L-1)) t*(L-1)) :
    ∀ᶠ K : ℕ in atTop, ∀ C : PrimeCondition, ∀ᶠ X : ℕ in atTop, 1-Real.exp (-A*K/Real.log K) < relative X C.accept (fun p =>
      let D := ⌈b*K/Real.log K⌉₊
      D≤(joined (certifiedFamily K (H K)) p).card ∧ ((Ico 1 p).image (fun n => n.factorial%p)).card+D≤p-1) := by
  let c := L-1
  let m (K : ℕ) : ℝ := (certifiedFamily K (H K)).card
  let w := Proportional.scale
  have pc : 0<c := by dsimp [c]; linarith
  have count : Tendsto (fun K => m K*w K) atTop (𝓝 c) := by
    simpa only [c,m,w,certified_family_card,Proportional.scale,mul_div_assoc,one_mul] using
      length_asymptotic mass hL hw
  have ratio := (tendsto_const_nhds (x:=b)).div count pc.ne'
  have coeff : Tendsto (fun K => tiltRate (b/(m K*w K)) t*(m K*w K)) atTop
      (𝓝 (tiltRate (b/c) t*c)) :=
    (((tendsto_const_nhds (x:=-t)).mul ratio).sub (tendsto_const_nhds (x:=Real.log (GapTail.base (Real.exp (-t)))))).mul count
  filter_upwards [coeff.eventually_const_lt hA,count.eventually_const_lt pc,eventually_ge_atTop 2]
    with K hrate hmass hK
  let s := certifiedFamily K (H K)
  let a := b/(m K*w K)
  let d := tiltRate a t
  have logpos : 0<Real.log K := Real.log_pos (by exact_mod_cast (show 1<K by omega))
  have kp : 0<(K:ℝ) := by exact_mod_cast (show 0<K by omega)
  have wp : 0<w K := div_pos logpos kp
  have mp : 0<m K := pos_of_mul_pos_left hmass wp.le
  have dp : 0<d := pos_of_mul_pos_left (pA.trans hrate) hmass.le
  have threshold : a*(s.card:ℝ)=b*K/Real.log K := by
    change b/(m K*(Real.log K/K))*m K=_
    field_simp [mp.ne',logpos.ne',kp.ne']
  have exponent : -d*(s.card:ℝ)< -A*K/Real.log K := by
    have rate : A/w K < d*m K := (div_lt_iff₀ wp).mpr (by
      simpa only [mul_assoc] using hrate)
    have inv : A/w K=A*K/Real.log K := by
      dsimp [w,Proportional.scale]
      field_simp [kp.ne',logpos.ne']
    rw [inv] at rate
    simpa only [neg_mul,neg_div] using neg_lt_neg rate
  let target := Real.exp (-A*K/Real.log K)
  let small := Real.exp (-d*(s.card:ℝ))
  have slack : 0<target-small := sub_pos.mpr (Real.exp_lt_exp.mpr exponent)
  have ob (i : Nat.Primes) (hi : i∈s) : obstructed i.val :=
    digit_obstructed i.prop (certified_family_mem.mp hi).2.2
  intro C
  have three (i : Nat.Primes) (hi : i∈s) : 2 < i.val := lt_of_le_of_lt hK (certified_family_mem.mp hi).1
  filter_upwards [relative_finite_band pit C s three ob ht dp.le (le_refl d) slack,
    C.limit.eventually_const_lt C.positive] with X hh positive
  change relative X C.accept _<small+(target-small) at hh
  rw [add_sub_cancel] at hh
  apply (sub_lt_sub_left hh 1).trans_le
  rw [← relative_complement X C.accept (fun p => ((joined s p).card:ℝ)<a*s.card) positive]
  apply relative_mono_on
  intro p _ _ enough
  have bound := le_of_not_gt enough
  rw [threshold] at bound
  have ce := Nat.ceil_le.mpr bound
  exact ⟨ce,(Nat.add_le_add_left ce _).trans (joined_deficit s p)⟩

#print axioms relative_tilt_band
end
end Erdos478.SolvableConditioning
