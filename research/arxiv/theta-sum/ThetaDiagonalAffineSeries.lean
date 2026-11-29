import ThetaDiagonalLogTail

/-! The affine logarithmic model for all odd indices, with an explicit finite tail. -/
namespace Arxiv.«2501.03234».ThetaDiagonalAffineSeries
open Finset Filter Real ThetaDiagonalLogTail ThetaDivisibleDiagonal
noncomputable section

def w (j : ℕ) := ((odds j)^2)⁻¹
def g (p : ℕ) (a : ℝ) (j : ℕ) := w j*((log (p:ℝ)-log (odds j))/2+a)
def constant (a : ℝ) := ∑' j : ℕ,w j*(a-log (odds j)/2)

private theorem control {a t v : ℝ} (ht : 0≤t) (htv : t≤v) :
    |(t-v)/2+a|≤(|a|+1)*(1+v) := by
  rw [abs_le]
  constructor <;> nlinarith only [ht,htv,le_abs_self a,neg_abs_le a,
    mul_nonneg (abs_nonneg a) (ht.trans htv)]

theorem bound {p j : ℕ} (hp : 1≤p) (hj : (p:ℝ)≤odds j) (a : ℝ) :
    |g p a j|≤(|a|+1)*term (odds j) := by
  have hp' : 1≤(p:ℝ) := by exact_mod_cast hp
  have h := control (a:=a) (log_nonneg hp') (log_le_log (by linarith : 0<(p:ℝ)) hj)
  unfold g w term
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤((odds j)^2)⁻¹)]
  apply (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq
  ring

theorem total {p : ℕ} (a : ℝ) : HasSum (g p a) (π^2/16*log p+constant a) := by
  have hz : Summable (fun j : ℕ => w j*(a-log (odds j)/2)) := by
    have hs : Summable (fun j : ℕ => term (odds j)) := by simpa using summable_shift 0
    apply Summable.of_norm_bounded (hs.mul_left (|a|+1))
    intro j
    rw [Real.norm_eq_abs]
    have h := bound (p:=1) (j:=j) (by decide) (by simp [odds]) a
    simpa only [g,Nat.cast_one,log_one,zero_sub,neg_div,sub_eq_neg_add,add_zero] using h
  have hw : HasSum w (π^2/8) := odd_reciprocal_square
  have h := (hw.mul_right (log (p:ℝ)/2)).add hz.hasSum
  rw [show π^2/16*log (p:ℝ)+constant a=(π^2/8)*(log (p:ℝ)/2)+constant a by ring]
  exact h.congr_fun (g:=g p a) (fun j => by dsimp [g];ring)

theorem cutoff {p : ℕ} (hp : 1≤p) (a : ℝ) :
    |(π^2/16*log p+constant a)-∑ j∈range (p/2),g p a j|≤
      2*(|a|+1)*(3+log p)/p := by
  let m := p/2
  have hp' : 1≤(p:ℝ) := by exact_mod_cast hp
  have hp₀ : 0<(p:ℝ) := by linarith
  have hm : (p:ℝ)≤odds m := by dsimp [odds,m];exact_mod_cast (show p≤2*(p/2)+1 by omega)
  have hM : odds m≤2*(p:ℝ) := by dsimp [odds,m];exact_mod_cast (show 2*(p/2)+1≤2*p by omega)
  have hx : 0<odds m := hp₀.trans_le hm
  have hlog := log_le_sub_one_of_pos (div_pos hx hp₀)
  rw [log_div hx.ne' hp₀.ne'] at hlog
  have hd : odds m/(p:ℝ)≤2 := (div_le_iff₀ hp₀).mpr hM
  have hmaj : major (odds m)≤(3+log p)/p := by
    unfold major
    apply div_le_div₀ (by linarith [log_nonneg hp']) (by linarith only [hlog,hd]) hp₀ hm
  apply le_of_tendsto (((total (p:=p) a).tendsto_sum_nat.sub_const _).abs)
  filter_upwards [eventually_ge_atTop m] with n hn
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn
  rw [hk,sum_range_add,add_sub_cancel_left]
  have h (i : ℕ) (_ : i∈range k) :
      |g p a (m+i)|≤(|a|+1)*term (odds (m+i)) := by
    apply bound hp _ a
    exact hm.trans (by dsimp [odds];push_cast;linarith only [show 0≤(i:ℝ) by positivity])
  have H := (abs_sum_le_sum_abs _ (range k)).trans (sum_le_sum h)
  rw [←mul_sum] at H
  apply (H.trans (mul_le_mul_of_nonneg_left (finite_tail m k) (by positivity))).trans
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmaj (show 0≤(2:ℝ) by norm_num)) (show 0≤|a|+1 by positivity)).trans_eq (by ring)

#print axioms total
#print axioms cutoff
end
end Arxiv.«2501.03234».ThetaDiagonalAffineSeries
