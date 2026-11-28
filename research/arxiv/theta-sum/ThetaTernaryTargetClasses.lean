import ThetaTernaryClassMeans

/-! A bias in a prime-class mean and uniform profinite approximation force an
entire reduced progression on which the bias persists at every large odd target. -/
namespace Arxiv.«2501.03234».ThetaTernaryTargetClasses
open Finset Filter Real ThetaOddTargetProfiles ThetaCharacterPrimeMeans ThetaNaturalPrimeMeans ThetaPrimeDensity
noncomputable section
open scoped Topology

theorem witness (hAP : ProgressionMangoldt) {r : ℕ} (hr : r<3) (hu : r.Coprime 3)
    {f : ℕ → ℝ} {b L : ℝ} (hlim : Tendsto (classMean r f) atTop (𝓝 L)) (hb : b<L) (Y : ℕ) :
    ∃ p : ℕ,Y≤p ∧ p.Prime ∧ p%3=r ∧ b<f p := by
  by_contra! h
  let A X := primeSet (fun n => n%3=r) X
  let B := ∑ p∈range Y,|f p-b|
  have hB : 0≤B := sum_nonneg (fun p _ => abs_nonneg _)
  have hs (X : ℕ) : ∑ p∈A X,f p≤(A X).card*b+B := by
    have hh := sum_le_sum (s:=A X) (f:=f) (g:=fun p => b+(if p<Y then |f p-b| else 0)) (fun p hp => by
      simp only [A,primeSet,mem_filter] at hp
      have hpr := Nat.prime_of_mem_primesLE hp.1
      have hc := hp.2
      split_ifs with hy
      · linarith only [le_abs_self (f p-b)]
      · simpa only [add_zero] using h p (by omega) hpr hc)
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,←sum_filter] at hh
    exact hh.trans (add_le_add_right (sum_le_sum_of_subset_of_nonneg
      (fun p hp => mem_range.mpr (mem_filter.mp hp).2) (fun p _ _ => abs_nonneg (f p-b))) _)
  have hd := class_prime_density hAP (q:=3) (by decide) hu hr
  rw [show Nat.totient 3=2 by decide] at hd
  let t := (L-b)/2
  have ht : 0<t := by dsimp [t];linarith
  have hpi : Tendsto (fun X : ℕ => (X.primeCounting:ℝ)) atTop atTop := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp Nat.tendsto_primeCounting
  obtain ⟨X,hx,⟨hπ,hc⟩,hf⟩ := (Eventually.exists ((hlim.eventually_const_lt (show b+t<L by dsimp [t];linarith)).and
    (((hpi.eventually_gt_atTop (4*(B/t+1))).and (hd.eventually_const_lt (by norm_num : (1/4:ℝ)<1/(↑(2:ℕ):ℝ)))).and
      (hpi.eventually_gt_atTop (0:ℝ)))))
  change 0<(X.primeCounting:ℝ) at hf
  change _<(X.primeCounting:ℝ) at hπ
  change _<((A X).card:ℝ)/X.primeCounting at hc
  have hcnt := (lt_div_iff₀ hf).mp hc
  have hA : B/t<(A X).card := by linarith only [hcnt,hπ]
  have hpos : 0<((A X).card:ℝ) := (div_nonneg hB ht.le).trans_lt hA
  have hlarge := (div_lt_iff₀ ht).mp hA
  change b+t<(∑ p∈A X,f p)/(A X).card at hx
  have h₂ := (lt_div_iff₀ hpos).mp hx
  linarith only [h₂,hs X,hlarge]

theorem refinement {f : ℕ → ℝ} (hf : Approx f) (hAP : ProgressionMangoldt) {r : ℕ}
    (hr : r<3) (hu : r.Coprime 3) {b L : ℝ} (hlim : Tendsto (classMean r f) atTop (𝓝 L))
    (hb : b<L) :
    ∃ M a : ℕ, 0<M ∧ 6∣M ∧ a<M ∧ a.Coprime M ∧ a%3=r ∧
      ∀ᶠ n : ℕ in atTop, Odd n → n%M=a → b<f n := by
  let η := (L-b)/4
  have hη : 0<η := by dsimp [η];linarith
  obtain ⟨k,g,h⟩ := hf η hη
  obtain ⟨Y,hY⟩ := eventually_atTop.mp h
  let M := 6*k.factorial
  have hM : 0<M := Nat.mul_pos (by decide) (Nat.factorial_pos _)
  have h₃ : 3∣M := dvd_mul_of_dvd_left (by decide : 3∣6) _
  have hk : k.factorial∣M := dvd_mul_left _ _
  obtain ⟨p,hp,hpr,hres,hv⟩ := witness hAP hr hu hlim (show b+3*η<L by dsimp [η];linarith) (max Y (M+3))
  have hpM : M<p := by omega
  have hodd := hpr.odd_of_ne_two (by omega)
  have hcop := hpr.coprime_iff_not_dvd.mpr (fun hh => (Nat.le_of_dvd hM hh).not_gt hpM)
  refine ⟨M,p%M,hM,dvd_mul_right _ _,Nat.mod_lt _ hM,?_,?_,?_⟩
  · change (p%M).gcd M=1
    rw [←Nat.gcd_rec M p,Nat.gcd_comm]
    exact hcop
  · rwa [Nat.mod_mod_of_dvd _ h₃]
  filter_upwards [h] with n hn ho hclass
  have heq : n%k.factorial=p%k.factorial := by
    simpa only [Nat.mod_mod_of_dvd _ hk] using congrArg (·%k.factorial) hclass
  have ha := abs_le.mp (hn ho)
  have hc := abs_le.mp (hY p (by omega) hodd)
  rw [heq] at ha
  linarith only [ha.1,hc.2,hv,hη]

#print axioms witness
#print axioms refinement
end
end Arxiv.«2501.03234».ThetaTernaryTargetClasses
