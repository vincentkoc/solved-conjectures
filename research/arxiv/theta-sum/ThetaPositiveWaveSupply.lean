import ThetaWaveHeightScales
import ThetaUpperClassRetention
import ThetaPositiveWaveWindow

/-! Many primes at every large height simultaneously have a positive original sum and large surviving waves. -/
namespace Arxiv.«2501.03234».ThetaPositiveWaveSupply
open Finset Filter Real ThetaEndpointNestedProgression ThetaPositiveWaveProgressions ThetaEndpointPrimeWindow
open ThetaUniformPrimeClasses ThetaOccupancyScales ThetaUpperClassRetention
noncomputable section
open scoped Classical

def marked (A : ℝ) (J b p : ℕ) : Prop := pattern J b p ∧ (p:ℝ)*log p/4 < (S p:ℝ) ∧
  |(S p:ℝ)/p-log p/2| < A*(1+log (log p))^2

def supply (X J b : ℕ) (A : ℝ) := upperGood X (common b) 1 (marked A J b)

theorem at_height (H : Maynard) : ∃ A c : ℝ,0<A ∧ 0<c ∧ ∃ J : ℕ,∀ B≥J,∀ᶠ X : ℕ in atTop,
    ∃ b≥B,16384*(log (length b:ℝ))^2≤ saving X ∧ saving X<262144*(log (length b:ℝ))^2 ∧
    let q := common b
    let n := ((supply X J b A).card:ℝ)
    ((primes X q 1).card:ℝ)≤2*n ∧ c*((X:ℝ)*log q)≤n*(sqrt q*q.totient*log X) := by
  obtain ⟨J,hJ⟩ := alignment
  obtain ⟨A,hA,Q,hQ⟩ := centered H
  obtain ⟨c,hc,Q',hQ'⟩ := square_root_budget H
  obtain ⟨P,hP⟩ := eventually_atTop.mp (ThetaPositiveWaveWindow.small_relative hA)
  obtain ⟨M,hM⟩ := eventually_atTop.mp logs
  refine ⟨A,c/2,hA,by positivity,J,fun B hB => ?_⟩
  let t := max 2 (max B (max P (max M (max Q Q'))))
  filter_upwards [ThetaWaveHeightScales.coverage t,hQ,hQ',bounds] with X hs hE hF hx
  obtain ⟨b,hb,hlo,hhi⟩ := hs
  dsimp [t] at hb
  let q := common b
  let G (p : ℕ) := |(S p:ℝ)/p-log p/2| < A*(1+log (log p))^2
  have hge : b+1 ≤ q := index_le b
  have hq : 1<q := by omega
  have he : (q:ℝ)≤exp (saving X) := (log_le_iff_le_exp (by exact_mod_cast common_pos b)).mp
    ((hM b (by omega)).2.2.trans hlo)
  have hclass := hE q 1 (by omega) he hq (Nat.coprime_one_left _)
  have hn := hF q 1 (by omega) he hq (Nat.coprime_one_left _)
  have he₄ : 4*exp (-(4*saving X))≤1 := by
    rw [exp_neg]
    rw [←div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul]
    linarith only [add_one_le_exp (4*saving X),hx.2.2.1]
  have hbad : 4*(bad (fun p => ¬G p) X q 1:ℝ) ≤ (primes X q 1).card := by
    have hh : bad (fun p => ¬G p) X q 1=bad (fun p : ℕ =>
        A*(1+log (log p))^2≤|(S p:ℝ)/p-log p/2|) X q 1 := by
      simp only [G,not_lt]
    rw [hh]
    nlinarith only [hclass,mul_le_mul_of_nonneg_left he₄ (Nat.cast_nonneg (α:=ℝ) (primes X q 1).card)]
  have hret := retain G hn.1 hbad
  have hsub : upperGood X q 1 G ⊆ supply X J b A := by
    intro p hp
    obtain ⟨hK,htop,hgood⟩ := mem_filter.mp hp
    obtain ⟨hle,hr⟩ := mem_filter.mp hK
    have hp' := (Nat.mem_primesLE.mp hle).2
    have hres : p ≡ 1 [MOD q] := by change p%q=1%q;rw [hr,Nat.mod_eq_of_lt hq]
    have hd := (Nat.modEq_iff_dvd' hp'.one_le).mp hres.symm
    have hqp := Nat.le_of_dvd (show 0 < p-1 by have := hp'.two_le;omega) hd
    apply mem_filter.mpr
    exact ⟨hK,htop,hJ b (by omega) p hp' hres,hP p (by omega) hp' hgood,hgood⟩
  have hh : ((primes X q 1).card:ℝ)≤2*(supply X J b A).card :=
    hret.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hsub)) (by norm_num))
  refine ⟨b,by omega,hlo,hhi,hh,?_⟩
  have hden : 0≤ sqrt (q:ℝ)*q.totient*log X := by
    apply mul_nonneg (by positivity)
    linarith only [hx.2.1]
  change c/2*((X:ℝ)*log q)≤(supply X J b A).card*(sqrt q*q.totient*log X)
  linarith only [hn.2,mul_le_mul_of_nonneg_right hh hden]

theorem near_full (H : Maynard) : ∃ A : ℝ,0<A ∧ ∃ J : ℕ,∀ B≥J,∀ ε : ℝ,0<ε →
    ∀ᶠ X : ℕ in atTop,∃ b≥B,16384*(log (length b:ℝ))^2≤ saving X ∧
    saving X<262144*(log (length b:ℝ))^2 ∧ (X:ℝ)^(1-ε)≤(supply X J b A).card := by
  obtain ⟨A,c,hA,hc,J,h⟩ := at_height H
  obtain ⟨M,hM⟩ := eventually_atTop.mp logs
  refine ⟨A,hA,J,fun B hB ε hε => ?_⟩
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h (max B M) (hB.trans (le_max_left ..)),bounds,
    saving_tendsto.eventually_ge_atTop (log (1/c)),(tendsto_log_atTop.comp hl).eventually_ge_atTop (4/ε)]
    with X hx hb hc' hε'
  change 4/ε≤log (log (X:ℝ)) at hε'
  obtain ⟨b,hb',hlo,hhi,_,hlower⟩ := hx
  let q := common b
  let s := saving X
  let n := ((supply X J b A).card:ℝ)
  obtain ⟨hv,hqlo,hqhi⟩ := hM b (by omega)
  have hq₁ : 1≤log (q:ℝ) := by nlinarith only [hv,hqlo,sq_nonneg (log (length b:ℝ)-1)]
  have hqpos : (0:ℝ)<q := by exact_mod_cast common_pos b
  have hq : (q:ℝ)≤exp s := (log_le_iff_le_exp hqpos).mp (hqhi.trans hlo)
  have hq' : (1:ℝ)≤q := by exact_mod_cast common_pos b
  have h₁ := (sqrt_le_self_iff.mpr (Or.inr hq')).trans hq
  have h₂ := (show (q.totient:ℝ)≤q by exact_mod_cast Nat.totient_le q).trans hq
  have hL : 1≤log (X:ℝ) := hb.2.1
  have h₃ : log (X:ℝ)≤exp s := by
    apply le_trans _ hb.2.2.2.2.1
    nlinarith only [hL,sq_nonneg (log (X:ℝ)),mul_nonneg (sq_nonneg (log (X:ℝ))) (by linarith : 0≤log (X:ℝ))]
  have hD := mul_le_mul (mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (exp_pos _).le) h₃
    (by linarith : 0≤log (X:ℝ)) (by positivity)
  change c*((X:ℝ)*log q)≤n*(sqrt q*q.totient*log X) at hlower
  have hh := ((mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hb.1.le hq₁) hc.le).trans hlower).trans
    (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _))
  have hc₁ : 1≤c*exp s := by
    have hh := (log_le_iff_le_exp (show 0<1/c by positivity)).mp hc'
    rwa [div_le_iff₀ hc,mul_comm] at hh
  have hX : (X:ℝ)≤n*exp (4*s) := by
    calc _ ≤ X*(c*exp s) := le_mul_of_one_le_right hb.1.le hc₁
         _ = c*X*exp s := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right hh (exp_pos _).le
         _ = _ := by rw [show (4:ℝ)=(4:ℕ) by norm_num,exp_nat_mul];ring
  have hpos : 0<1+log (log (X:ℝ)) := by linarith only [log_nonneg hL]
  have hscale : 4*s≤log (X:ℝ)*ε := by
    have hg : 4≤(1+log (log (X:ℝ)))*ε := by
      linarith only [(div_le_iff₀ hε).mp hε',hε]
    have hh := mul_le_mul_of_nonneg_left hg (show 0≤log (X:ℝ) by linarith)
    have h₀ : 4*log (X:ℝ)/(1+log (log (X:ℝ)))≤log (X:ℝ)*ε := by
      rw [div_le_iff₀ hpos];linarith only [hh]
    have hnon : 0≤log (X:ℝ)/(1+log (log (X:ℝ))) := div_nonneg (by linarith) hpos.le
    change 4*(log (X:ℝ)/(1+log (log (X:ℝ)))/268435456)≤_
    rw [mul_div_assoc] at h₀
    linarith only [h₀,hnon]
  have hpower : exp (4*s)≤(X:ℝ)^ε := by rw [rpow_def_of_pos hb.1];exact exp_le_exp.mpr hscale
  refine ⟨b,by omega,hlo,hhi,?_⟩
  rw [rpow_sub hb.1,rpow_one,div_le_iff₀ (rpow_pos_of_pos hb.1 _)]
  exact hX.trans (mul_le_mul_of_nonneg_left hpower (Nat.cast_nonneg _))

#print axioms near_full
#print axioms at_height
end
end Arxiv.«2501.03234».ThetaPositiveWaveSupply
