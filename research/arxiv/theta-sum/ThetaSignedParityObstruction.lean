import ThetaNegativePrefixBlocks

/-! A small original prime theta value forces many even-biased quotient prefixes in aggregate. -/
namespace Arxiv.«2501.03234».ThetaSignedParityObstruction
open Finset Filter Real ThetaCotangentTriangle ThetaShortReciprocalBlocks ThetaDyadicDiscrepancy
open ThetaResonantBlock ThetaResonanceScales ThetaNegativePrefixBlocks
noncomputable section

def total (p : ℕ) [Fact p.Prime] := ∑ i∈Ico (lowerLevel p) (depth p),charge p i

theorem negative {p : ℕ} [Fact p.Prime] (hp : p%2=1) (h36 : 36≤p)
    (hS : (S p:ℝ)≤(p:ℝ)*log p/100) :
    (p:ℝ)*(depth p:ℝ)/256 ≤ -block p 0 (p/2) := by
  have h := small_sum_forces_triangle hp h36 hS
  have hx : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h6 : 2*log 6≤log (p:ℝ) := by
    simpa only [log_pow,Nat.cast_ofNat] using log_le_log (show 0<(6:ℝ)^2 by positivity)
      (show (6:ℝ)^2≤p by exact_mod_cast h36)
  have hcoef : (1:ℝ)/32 ≤ 3/(4*Real.pi^2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [pow_le_pow_left₀ pi_pos.le pi_lt_four.le 2]
  have hl : 0≤log (p:ℝ) := log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_le)
  have hm := S_sub_lowerTriangle_log hp
  rw [lower_eq hp,log_div hx.ne' (by norm_num)] at hm
  have hh : (1:ℝ)/32*p*(log p/2) ≤ (S p:ℝ)-block p 0 (p/2) := by
    apply le_trans _ hm
    gcongr
    linarith
  have hs : block p 0 (p/2) ≤ 0 := by nlinarith only [hS,hh,mul_nonneg hx.le hl]
  rwa [abs_of_nonpos hs] at h

theorem aggregate : ∀ᶠ p : ℕ in atTop,∀ hp : p.Prime,_root_.Odd p →
    letI : Fact p.Prime := ⟨hp⟩
    (S p:ℝ)≤(p:ℝ)*log p/100 → (depth p:ℝ)/1024 < total p := by
  filter_upwards [scales] with p hc
  intro hp ho
  let : Fact p.Prime := ⟨hp⟩
  intro hS
  obtain ⟨h36,hs,hsmall,hst,hhalf,_,_,_⟩ := hc
  have hh := negative (Nat.odd_iff.mp ho) h36 hS
  let s := lowerLevel p
  let t := depth p
  have he := tiled (p:=p) (p/2) t
  rw [min_eq_left hhalf] at he
  change (∑ i∈range t,tile p i)=_ at he
  rw [←he,←sum_neg_distrib,←sum_range_add_sum_Ico (fun i => -tile p i) hst] at hh
  have hlo : ∑ i∈range s,-tile p i≤8*(p:ℝ)*(s:ℝ)^2 := by
    calc _ ≤ ∑ _i∈range s,8*(p:ℝ)*s := by
           apply sum_le_sum
           intro i hi
           apply ((neg_le_abs _).trans (trivial_tile i)).trans
           gcongr
           exact_mod_cast mem_range.mp hi
         _ = _ := by simp;ring
  have hb := sum_le_sum (s:=Ico s t) (fun i _ => tile_lower (p:=p) i)
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,Nat.card_Ico] at hb
  have hcap : ((t-s:ℕ):ℝ)*(p/4096:ℝ) ≤ (t:ℝ)*(p/4096:ℝ) := by gcongr;exact Nat.sub_le ..
  have hs' : 8192*(s:ℝ)^2 ≤ t := by exact_mod_cast hsmall
  have ht : 0<(t:ℝ) := by exact_mod_cast (show 0<depth p by omega)
  have hp' : (0:ℝ)<p := by exact_mod_cast hp.pos
  change _ ≤ ((t-s:ℕ):ℝ)*(p/4096:ℝ)+2*p*total p at hb
  change (p:ℝ)*t/256≤(∑ i∈range s,-tile p i)+(∑ i∈Ico s t,-tile p i) at hh
  change (t:ℝ)/1024<total p
  by_contra! h
  nlinarith only [hh,hlo,hb,hcap,mul_le_mul_of_nonneg_left hs' hp'.le,
    mul_le_mul_of_nonneg_left h hp'.le,mul_pos hp' ht]

theorem growth (H : ∀ᶠ p : ℕ in atTop,∀ hp : p.Prime,_root_.Odd p →
    letI : Fact p.Prime := ⟨hp⟩
    total p≤(depth p:ℝ)/1024) (n : ℕ) : type_of% (conjecture_4_4 n) := by
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [aggregate,H,hl.eventually_gt_atTop (100*(n:ℝ))] with p hh hu hlog
  intro hp ho
  let : Fact p.Prime := ⟨hp⟩
  have hsum : (p:ℝ)*log p/100 < (S p:ℝ) := by
    by_contra! h
    exact (hh hp ho h).not_ge (hu hp ho)
  change 100*(n:ℝ)<log (p:ℝ) at hlog
  have h := mul_lt_mul_of_pos_right hlog (Nat.cast_pos.mpr hp.pos : 0<(p:ℝ))
  exact_mod_cast (show (n:ℝ)*(p:ℝ)<(S p:ℝ) by linarith)

#print axioms negative
#print axioms aggregate
#print axioms growth
end
end Arxiv.«2501.03234».ThetaSignedParityObstruction
