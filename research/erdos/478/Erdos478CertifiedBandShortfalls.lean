import Erdos478PrefixDeficitBounds
import Erdos478DensityOneGapBands

/-! Every certified length of a proportional band can be used in the
exponential endpoint estimate. The count of eligible lengths supplies the
full coefficient of the band. -/

namespace Erdos478.StoppedGaps
open Filter Finset Topology GapDensity GapSieve GapBands Proportional BandWeights PrimeLengthSieve
open scoped Classical
noncomputable section

def takeAll : Selection := fun _ _ => true

theorem takeAll_number (x : History) (n : ℕ) : selectedNumber takeAll x n=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [selectedNumber,takeAll,ih]

theorem takeAll_lengths (f : Schedule) (x : History) (n : ℕ) :
    chosenLengths f takeAll x n=window f n := by simp [chosenLengths,chosenSteps,takeAll,window]

theorem finite_endpoint_tail (pit : DegreeOnePrimeIdealTheorem) (s : Finset Nat.Primes)
    (obs : ∀ i∈s, obstructed i.val) {a t d : ℝ} (ht : 0≤t) (hd : 0≤d)
    (rate : d≤tiltRate a t) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ X : ℕ in atTop, fraction X (fun p => ((joined s p).card:ℝ)<a*s.card) <
      Real.exp (-d*s.card)+ε := by
  let f := enumerate s
  have pred : selectedOnPast takeAll := fun _ _ _ _ => rfl
  have step := physical_prefix_frequency pit f s.card (enumerate_ordered s)
    (fun i hi => obs _ (enumerate_mem s hi)) takeAll pred ht hd rate s.card he
  filter_upwards [step] with X hX
  apply lt_of_le_of_lt _ hX
  unfold fraction
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  obtain ⟨prime,low⟩ := mem_filter.mp hp
  apply mem_filter.mpr
  refine ⟨prime,s.card,le_rfl,?_,Or.inl ?_⟩
  · exact (takeAll_number _ _).ge
  · simpa only [takeAll_lengths,f,enumerate_window,takeAll_number] using low.le

theorem proportional_tilt_bound (pit : DegreeOnePrimeIdealTheorem) (mass : countingInput digitCertified 1)
    {H : ℕ → ℕ} {L b A t : ℝ} (hL : 1<L) (hw : Tendsto (fun K : ℕ => (H K:ℝ)/K) atTop (𝓝 L))
    (ht : 0≤t) (pA : 0<A) (hA : A < tiltRate (b/(L-1)) t*(L-1)) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ X : ℕ in atTop, 1-Real.exp (-A*K/Real.log K) < fraction X (fun p =>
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
  filter_upwards [finite_endpoint_tail pit s ob ht dp.le (le_refl d) slack,eventually_ge_atTop 2] with X hh hX
  change fraction X _<small+(target-small) at hh
  rw [add_sub_cancel] at hh
  apply (sub_lt_sub_left hh 1).trans_le
  apply Proportional.fraction_lower hX
  intro p enough
  have bound := le_of_not_gt enough
  rw [threshold] at bound
  have ce := Nat.ceil_le.mpr bound
  exact ⟨ce,(Nat.add_le_add_left ce _).trans (joined_deficit s p)⟩

#print axioms takeAll
#print axioms takeAll_number
#print axioms takeAll_lengths
#print axioms finite_endpoint_tail
#print axioms proportional_tilt_bound
end
end Erdos478.StoppedGaps
