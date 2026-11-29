import ThetaEndpointReciprocalExamples

/-! An explicit subpower gain over square-root cancellation in the theta reciprocal-sum window. -/
namespace Arxiv.«2501.03234».ThetaEndpointReciprocalGain
open Filter Real Finset ThetaSquarefreeEndpoint ThetaEndpointPrimeWindow ThetaEndpointLargeWave
open ThetaEndpointReciprocalExamples ThetaAdditiveReciprocity ThetaReciprocalPrefixes
noncomputable section

theorem gain : ∀ᶠ a : ℕ in atTop,
    exp (log (length a:ℝ)/(32*log (log (length a:ℝ)))) ≤ (2:ℝ)^(steps a) := by
  filter_upwards [sizes,eventually_ge_atTop (2:ℕ)] with a hs ha
  let t := steps a
  let U := side a
  let x := log (length a:ℝ)
  have ht : 0 < t := Nat.two_pow_pos _
  have hu : t ≤ U := by unfold U side;nlinarith only [Nat.mul_le_mul_right t (show 1≤32*(a+1) by omega)]
  have ht' : (t:ℝ)=(2:ℝ)^a := by simp [t,steps]
  have hu' : (U:ℝ)=32*((a:ℝ)+1)*t := by simp [U,side,t]
  have hx : x=2*(t:ℝ)*log U := by simp [x,length,radius,t,U,log_pow];ring
  have ha' : (2:ℝ) ≤ a := by exact_mod_cast ha
  have h₂ : (1:ℝ)/2 ≤ log 2 := by linarith only [log_two_gt_d9]
  have ht₀ : (0:ℝ) < t := by exact_mod_cast ht
  have hlog := log_le_log ht₀ (show (t:ℝ) ≤ U by exact_mod_cast hu)
  rw [ht',log_pow] at hlog
  have hlo : 1 ≤ log (U:ℝ) := by nlinarith only [ha',hlog,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) a)]
  have htx : (t:ℝ) ≤ x := by
    rw [hx];nlinarith only [mul_le_mul_of_nonneg_left hlo ht₀.le,ht₀]
  have hlog₂ := log_le_log ht₀ htx
  rw [ht',log_pow] at hlog₂
  have haX : (a:ℝ)+1≤4*log x := by
    nlinarith only [hlog₂,ha',mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) a)]
  have hx₀ : 0 < log x := by linarith only [haX,ha']
  have h := hs.2.1
  change 8*x≤(U:ℝ) at h
  rw [hu'] at h
  have hbound : x≤16*(t:ℝ)*log x := by nlinarith only [h,mul_le_mul_of_nonneg_right haX ht₀.le]
  rw [show (2:ℝ)^(steps a)=exp ((steps a:ℝ)*log 2) by rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]]
  apply exp_le_exp.mpr
  change x/(32*log x)≤(t:ℝ)*log 2
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [hbound,mul_le_mul_of_nonneg_right h₂ (mul_nonneg ht₀.le hx₀.le)]

theorem primes (hL : TenthPowerOne) (K : ℕ) :
    ∃ N≥K,∃ p : ℕ,∃ hp : p.Prime,p%8=1 ∧ N^2 < p ∧ 1 ≤ log (N:ℝ) ∧
    32*(log (N:ℝ))^2 ≤ log p ∧ log p≤131072*(log (N:ℝ))^2 ∧
    letI : Fact p.Prime := ⟨hp⟩
    ∃ j : ℕ,0 < j ∧ j^2 < N ∧ ((j:ZMod p)/4)≠0 ∧
      sqrt N/16*exp (log N/(32*log (log N)))<‖recipSum N ((j:ZMod p)/4)‖ := by
  have H := (select_prime hL).and (products.and (gain.and sizes))
  obtain ⟨J,hJ⟩ := eventually_atTop.mp H
  let a := max J (max K 5)
  have ha : J ≤ a := le_max_left ..
  have ha' : 5 ≤ a := (le_max_right ..).trans (le_max_right ..)
  have hK : K ≤ a := (le_max_left ..).trans (le_max_right ..)
  obtain ⟨⟨p,hp,hclass,h8,hpN,hl,hu⟩,hs,hg,hsize⟩ := hJ a ha
  let D := radius a
  let N := length a
  let t := steps a
  have ht : a ≤ t := Nat.lt_two_pow_self.le
  have hD : 0 < D := by unfold D radius side steps;positivity
  have hside : t ≤ side a := by unfold side;nlinarith only [Nat.mul_le_mul_right t (show 1≤32*(a+1) by omega)]
  have hRD : side a ≤ D := Nat.le_self_pow (Nat.two_pow_pos a).ne' _
  have hDN : D ≤ N := Nat.le_self_pow (by decide : 2≠0) _
  have hK' := hK.trans (ht.trans (hside.trans (hRD.trans hDN)))
  have hT : 32≤2^t := (show 32=2^5 by decide).le.trans (Nat.pow_le_pow_right (by decide) (ha'.trans ht))
  have hA : 16<2^t := by omega
  obtain ⟨j,hj,H⟩ := detect hD hclass hA hs.1
  let : Fact p.Prime := ⟨hp⟩
  have ho := hp.odd_of_ne_two (by intro he;subst p;norm_num at h8)
  have hN : 0 < N := pow_pos hD 2
  have hh := transfer (p:=p) ho hN hpN ((mem_Ico.mp hj).2.le.trans hDN)
  have hnorm := norm_sub_norm_le (horizontal p N (j:ℤ)) (recipSum N ((j:ZMod p)/4))
  rw [norm_sub_rev] at hnorm
  have hjsq : j^2 < N := Nat.pow_lt_pow_left (mem_Ico.mp hj).2 (by decide)
  have hjp := ((mem_Ico.mp hj).2.trans_le hDN).trans ((Nat.le_self_pow (by decide : 2≠0) N).trans_lt hpN)
  have hj₀ : (j:ZMod p)≠0 := fun h => Nat.not_dvd_of_pos_of_lt (mem_Ico.mp hj).1 hjp ((ZMod.natCast_eq_zero_iff ..).mp h)
  have h₄ : (4:ZMod p)≠0 := by
    have h₂ : (2:ZMod p)≠0 := by
      intro h
      exact Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (show 2<p by have := hp.two_le;omega) ((ZMod.natCast_eq_zero_iff 2 p).mp h)
    simpa only [show (4:ZMod p)=(2:ZMod p)*2 by ring] using mul_ne_zero h₂ h₂
  refine ⟨N,hK',p,hp,h8,hpN,hsize.1,hl,hu,j,(mem_Ico.mp hj).1,hjsq,div_ne_zero hj₀ h₄,?_⟩
  have he : sqrt (N:ℝ)=(D:ℝ) := by change sqrt ((D^2:ℕ):ℝ)=_;rw [Nat.cast_pow,sqrt_sq (Nat.cast_nonneg _)]
  have ht32 : (32:ℝ)≤2^t := by exact_mod_cast hT
  have hd₁ : (1:ℝ) ≤ D := by exact_mod_cast hD
  rw [he]
  change (D:ℝ)/16*exp (log (N:ℝ)/(32*log (log N)))<_
  change exp (log (N:ℝ)/(32*log (log N)))≤(2:ℝ)^t at hg
  change ((2^t:ℕ):ℝ)*D/8<‖horizontal p N (j:ℤ)‖ at H
  rw [Nat.cast_pow,Nat.cast_ofNat] at H
  nlinarith only [mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (α:=ℝ) D),H,hnorm,hh,
    mul_le_mul ht32 hd₁ (by norm_num) (by positivity)]

#print axioms gain
#print axioms primes
end
end Arxiv.«2501.03234».ThetaEndpointReciprocalGain
