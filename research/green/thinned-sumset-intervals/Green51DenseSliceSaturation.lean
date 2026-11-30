import Green51SmallThinningProbability

/-! # The random sumset fills a fraction tending to one above the square-root scale -/

open scoped Pointwise

open Finset Filter Topology Real Green53BasisHoles Green51UniformSliceSpectrum Green51BalancedOmissions Green51SlicePoissonHistogram
namespace Green51ThinnedSumsetInterval
open scoped Classical Pointwise

noncomputable def saturation_failures (n t : ℕ) (ε : ℝ) :=
  (slice n t).filter fun A => ε ≤ 1-((A+A).card:ℝ)/(2:ℝ)^n

theorem saturation_tail {n t : ℕ} (room : t≤2^n) (large : 4≤t) {ε : ℝ} (ep : 0<ε) :
    ((saturation_failures n t ε).card:ℝ)/((2^n).choose t:ℝ) ≤ 3*(2:ℝ)^n/(ε*(t:ℝ)^2) := by
  let N := (2:ℝ)^n
  let P (A : Finset (Cube n)) := ε ≤ 1-((A+A).card:ℝ)/N
  have np : 0<N := by dsimp [N];positivity
  have tp : (0:ℝ)<t := by exact_mod_cast (show 0<t by omega)
  have pt (A : ↥(slice n t)) : (if P A.val then (1:ℝ) else 0)*(ε*(t:ℝ)^4) ≤ N*(ordered_energy A.val:ℝ)-(t:ℝ)^4 := by
    let e : ℝ := ordered_energy A.val
    let b : ℝ := (A.val+A.val).card
    have ez : 0≤e := by dsimp [e];positivity
    have v := subsample_energy (P:=A.val) Subset.rfl
    rw [(mem_powersetCard.mp A.property).2] at v
    have basic : (t:ℝ)^4≤b*e := by dsimp [b,e];exact_mod_cast v
    have bn : b≤N := by
      have lim := card_le_univ (A.val+A.val)
      have sz : Fintype.card (Cube n)=2^n := by simp [Cube,Fintype.card_pi]
      rw [sz] at lim;dsimp [b,N];exact_mod_cast lim
    have ne := basic.trans (mul_le_mul_of_nonneg_right bn ez)
    change (if P A.val then (1:ℝ) else 0)*(ε*(t:ℝ)^4)≤N*e-(t:ℝ)^4
    split_ifs with h
    · change ε≤1-b/N at h
      have x : b/N≤1-ε := by linarith
      have cap := mul_le_mul_of_nonneg_right ((div_le_iff₀ np).mp x) ez
      simp only [one_mul]
      nlinarith only [cap,basic,mul_le_mul_of_nonneg_left ne ep.le]
    · simp only [zero_mul];linarith
  have h := event_average (fun A : ↥(slice n t) => P A.val) _ _ pt
  have rate := slice_event_mean (n:=n) (s:=t) P
  rw [show Fintype.card (Cube n)=2^n by simp [Cube,Fintype.card_pi]] at rate
  rw [rate] at h
  have nz : ((slice n t).card:ℝ)≠0 := by
    simp [Green51UniformSliceSpectrum.slice,Cube,Fintype.card_pi,(Nat.choose_pos room).ne']
  have avg : finite_mean (fun A : ↥(slice n t) => N*(ordered_energy A.val:ℝ)-(t:ℝ)^4)=
      N*finite_mean (fun A : ↥(slice n t) => (ordered_energy A.val:ℝ))-(t:ℝ)^4 := by
    unfold finite_mean
    rw [sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,sub_div,mul_div_assoc]
    simp [nz,mul_comm]
  rw [avg] at h
  have data := mul_le_mul_of_nonneg_left (energy_mean room large) np.le
  have estimate : N*finite_mean (fun A : ↥(slice n t) => (ordered_energy A.val:ℝ))≤3*N*(t:ℝ)^2+(t:ℝ)^4 := by
    refine data.trans_eq ?_
    change N*(3*(t:ℝ)^2+(t:ℝ)^4/N)=_
    field_simp <;> ring
  rw [le_div_iff₀ (by positivity)]
  apply (mul_le_mul_iff_of_pos_right (show 0<(t:ℝ)^2 by positivity)).mp
  let prob := ((saturation_failures n t ε).card:ℝ)/((2^n).choose t:ℝ)
  change prob*(ε*(t:ℝ)^4)≤_ at h
  change prob*(ε*(t:ℝ)^2)*(t:ℝ)^2≤3*N*(t:ℝ)^2
  linarith

theorem typical_saturation (n t : ℕ→ℕ) (gt : Tendsto t atTop atTop) (room : ∀ᶠ i in atTop,t i≤2^(n i))
    (mass : Tendsto (fun i => (t i:ℝ)^2/(2:ℝ)^(n i)) atTop atTop) {ε : ℝ} (ep : 0<ε) :
    Tendsto (fun i => ((saturation_failures (n i) (t i) ε).card:ℝ)/((2^(n i)).choose (t i):ℝ)) atTop (𝓝 0) := by
  have lim : Tendsto (fun i => (3/ε)/((t i:ℝ)^2/(2:ℝ)^(n i))) atTop (𝓝 0) := tendsto_const_nhds.div_atTop mass
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
  · exact Eventually.of_forall fun i => by positivity
  · filter_upwards [(tendsto_atTop.mp gt) 4,room] with i big rt
    refine (saturation_tail rt big ep).trans_eq ?_
    have sp : (0:ℝ)<t i := by exact_mod_cast (show 0<t i by omega)
    field_simp <;> ring

end Green51ThinnedSumsetInterval

#print axioms Green51ThinnedSumsetInterval.saturation_failures
#print axioms Green51ThinnedSumsetInterval.saturation_tail
#print axioms Green51ThinnedSumsetInterval.typical_saturation
