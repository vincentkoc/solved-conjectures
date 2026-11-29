import ThetaNegativePrefixTail
import ThetaSignedParityObstruction

/-! Truncation to a hyperbola of denominator and numerator indices in the signed prefix obstruction. -/
namespace Arxiv.«2501.03234».ThetaParityHyperbola
open Finset Filter Real ThetaResonanceScales ThetaResonantBlock ThetaNegativePrefixCount
open ThetaNegativePrefixBlocks ThetaNegativePrefixTail ThetaSignedParityObstruction
noncomputable section

def budget (p : ℕ) := 2^68*p*(depth p+1)^5
def cutoff (p i : ℕ) := budget p/2^i+1
def kept (p i : ℕ) [Fact p.Prime] : ℝ :=
  (∑ k∈range (min (cutoff p i) (stop p i)),
    (column p (2^i) (stop p i) k (threshold i):ℝ)/((k:ℝ)+1))/(2:ℝ)^i

theorem split_charge (p i : ℕ) [Fact p.Prime] :
    charge p i = kept p i + tail p (2^i) (stop p i) (cutoff p i) (threshold i)/(2:ℝ)^i := by
  unfold charge kept tail
  rw [←add_div]
  congr 1
  let N := stop p i
  let K := cutoff p i
  by_cases h : K≤N
  · rw [min_eq_left h,sum_range_add_sum_Ico _ h]
  · rw [min_eq_right (by omega : N≤K),Ico_eq_empty (by omega : ¬K<N),sum_empty,add_zero]

theorem tail_small {p i : ℕ} [Fact p.Prime] (hp : p%2=1) (hi : i<depth p) :
    tail p (2^i) (stop p i) (cutoff p i) (threshold i)/(2:ℝ)^i ≤ 1/4096 := by
  let t := depth p
  let R := (2:ℝ)^i
  let J := 2^i
  let N := stop p i
  let K := cutoff p i
  let T := threshold i
  let F := tail p J N K T
  let u := (t:ℝ)+1
  let v := (i:ℝ)+1
  have hp' : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hR : 0<R := pow_pos (by norm_num) _
  have hJ : (J:ℝ)=R := by simp [J,R]
  have hu : 0<u := by dsimp [u];positivity
  have hv : 0<v := by dsimp [v];positivity
  have hvu : v≤u := by dsimp [v,u,t];exact_mod_cast Nat.succ_le_succ hi.le
  have hT : 0<T := div_pos hR (mul_pos (by norm_num) hv)
  have ht : 2^t≤p := Nat.pow_log_le_self 2 (Fact.out : p.Prime).ne_zero
  have hjp : 2^(i+1)≤p := (Nat.pow_le_pow_right (by decide) hi).trans ht
  have hJN : J≤N := le_min (by dsimp [J];rw [pow_succ] at hjp;omega)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hN : N≤p/2 := min_le_left ..
  have hN' : N≤2*J := (min_le_right ..).trans_eq (by simp [J,pow_succ,mul_comm])
  have hNre : (N:ℝ)≤2*R := by rw [←hJ];exact_mod_cast hN'
  have hNsub : ((N-J:ℕ):ℝ)≤2*R := (Nat.cast_le.mpr (Nat.sub_le ..)).trans hNre
  have hlog : log (p:ℝ)≤u := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1<2) p
    have hl := log_le_log hp' (show (p:ℝ)≤(2:ℝ)^(t+1) by exact_mod_cast h.le)
    rw [log_pow,Nat.cast_succ] at hl
    linarith only [hl,mul_le_mul_of_nonneg_left log_two_lt_d9.le hu.le,hu.le]
  have hH₀ : 0≤(harmonic (p/2):ℝ) := by
    exact_mod_cast (harmonic_pos (Nat.div_pos (Fact.out : p.Prime).two_le (by decide : 0<2)).ne').le
  have hH : (harmonic (p/2):ℝ)≤2*u := by
    have hx : (0:ℝ)<(p/2:ℕ) := by exact_mod_cast Nat.div_pos (Fact.out : p.Prime).two_le (by decide : 0<2)
    have hl := log_le_log hx (show ((p/2:ℕ):ℝ)≤p by exact_mod_cast Nat.div_le_self p 2)
    linarith only [harmonic_le_one_add_log (p/2),hl,hlog,show 1≤u by dsimp [u];linarith only [Nat.cast_nonneg (α:=ℝ) t]]
  have h := bound (p:=p) (K:=K) hp hN hJN hT
  change ((K:ℝ)+1)*T^3*F ≤ _ at h
  have hupp : ((K:ℝ)+1)*T^3*F ≤ 8192*p*R^3*u^2 := by
    apply h.trans
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hNsub (by positivity : 0≤256*(p:ℝ))) (pow_le_pow_left₀ (Nat.cast_nonneg _) hNre 2)
        (sq_nonneg _) (by positivity)) (sq_nonneg _)) _
    have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH₀ hH 2) (by positivity : 0≤256*(p:ℝ)*(2*R)*(2*R)^2)
    nlinarith only [hb]
  have hcap : (2:ℝ)^68*p*u^5 ≤ ((K:ℝ)+1)*R := by
    have hh := Nat.lt_mul_div_succ (budget p) (show 0<J by positivity [J])
    change budget p < J*K at hh
    have hc : (budget p:ℝ)≤J*K := by exact_mod_cast hh.le
    dsimp only [budget] at hc
    push_cast at hc
    change _ ≤ ((K:ℝ)+1)*R
    rw [hJ] at hc
    dsimp only [u,t]
    norm_num at hc ⊢
    linarith only [hc,hR.le]
  have hh : 4096*(8192*(p:ℝ)*R^3*u^2)*(16384*v)^3 ≤ ((K:ℝ)+1)*R^4 := by
    have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le hvu 3) (by positivity : 0≤(2:ℝ)^67*p*R^3*u^2)
    have h₂ := mul_le_mul_of_nonneg_right hcap (pow_nonneg hR.le 3)
    nlinarith only [h₁,h₂,mul_nonneg (show 0≤(p:ℝ)*R^3 by positivity) (pow_nonneg hu.le 5)]
  change F/R≤1/4096
  rw [div_le_div_iff₀ hR (by norm_num)]
  change ((K:ℝ)+1)*(R/(16384*v))^3*F ≤ _ at hupp
  rw [div_pow] at hupp
  have hh' := mul_le_mul_of_nonneg_right hupp (show 0≤4096*(16384*v)^3 by positivity)
  field_simp at hh'
  by_contra! hn
  have hstrict := mul_lt_mul_of_pos_left hn (show 0<((K:ℝ)+1)*R^3 by positivity)
  nlinarith only [hh,mul_le_mul_of_nonneg_right hh' (show 0≤4096*R^3 by positivity),hstrict]

def retained (p : ℕ) [Fact p.Prime] :=
  ∑ i∈Ico (lowerLevel p) (depth p),kept p i

/-- Number of numerator/endpoint pairs inspected, before omitting inadmissible short prefixes. -/
def cells (p : ℕ) := ∑ i∈Ico (lowerLevel p) (depth p),min (cutoff p i) (stop p i)*stop p i

theorem cell_bound (p : ℕ) (h : p.Prime) : cells p ≤ 4*budget p*depth p := by
  let t := depth p
  have ht : 2^t≤p := Nat.pow_log_le_self 2 h.ne_zero
  have hpB : p≤budget p := by
    unfold budget
    have h₁ : p≤2^68*p := by nlinarith only [Nat.mul_le_mul_right p (show 1≤(2:ℕ)^68 by decide)]
    exact h₁.trans (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _))
  have one (i : ℕ) (hi : i∈Ico (lowerLevel p) t) : min (cutoff p i) (stop p i)*stop p i≤4*budget p := by
    have hj : 2^i≤p := (Nat.pow_le_pow_right (by decide) (mem_Ico.mp hi).2.le).trans ht
    have hr : stop p i≤2*2^i := (min_le_right ..).trans_eq (by rw [pow_succ,Nat.mul_comm])
    have hk : 2^i*cutoff p i≤2*budget p := by
      unfold cutoff;rw [Nat.mul_add,Nat.mul_one]
      have hh := Nat.mul_div_le (budget p) (2^i)
      omega
    have hmain := Nat.mul_le_mul (min_le_left (cutoff p i) (stop p i)) hr
    nlinarith only [hmain,hk]
  apply (sum_le_sum one).trans
  simp only [sum_const,nsmul_eq_mul,Nat.card_Ico]
  calc _ ≤ t*(4*budget p) := Nat.mul_le_mul_right _ (Nat.sub_le ..)
       _ = _ := Nat.mul_comm ..

theorem original : ∀ᶠ p : ℕ in atTop,∀ hp : p.Prime,_root_.Odd p →
    letI : Fact p.Prime := ⟨hp⟩
    (S p:ℝ)≤(p:ℝ)*log p/100 → 3*(depth p:ℝ)/4096 < retained p := by
  filter_upwards [aggregate] with p hu
  intro hp ho
  let : Fact p.Prime := ⟨hp⟩
  intro hs
  have h := hu hp ho hs
  unfold total at h
  simp_rw [split_charge] at h
  rw [sum_add_distrib] at h
  have hh := sum_le_sum (s:=Ico (lowerLevel p) (depth p)) (fun i hi => tail_small (p:=p) (Nat.odd_iff.mp ho) (mem_Ico.mp hi).2)
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico] at hh
  have hcap : ((depth p-lowerLevel p:ℕ):ℝ)*(1/4096)≤(depth p:ℝ)/4096 := by
    rw [mul_one_div];gcongr;exact Nat.sub_le ..
  change 3*(depth p:ℝ)/4096 < ∑ i∈Ico (lowerLevel p) (depth p),kept p i
  linarith only [h,hh,hcap]

theorem growth (H : ∀ᶠ p : ℕ in atTop,∀ hp : p.Prime,_root_.Odd p →
    letI : Fact p.Prime := ⟨hp⟩
    retained p≤3*(depth p:ℝ)/4096) (n : ℕ) : type_of% (conjecture_4_4 n) := by
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [original,H,hl.eventually_gt_atTop (100*(n:ℝ))] with p hh hu hlog
  intro hp ho
  let : Fact p.Prime := ⟨hp⟩
  have hsum : (p:ℝ)*log p/100 < (S p:ℝ) := by
    by_contra! h
    exact (hh hp ho h).not_ge (hu hp ho)
  change 100*(n:ℝ)<log (p:ℝ) at hlog
  have h := mul_lt_mul_of_pos_right hlog (Nat.cast_pos.mpr hp.pos : 0<(p:ℝ))
  exact_mod_cast (show (n:ℝ)*(p:ℝ)<(S p:ℝ) by linarith)

#print axioms cell_bound
#print axioms original
#print axioms growth
#print axioms tail_small
end
end Arxiv.«2501.03234».ThetaParityHyperbola
