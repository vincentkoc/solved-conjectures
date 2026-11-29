import ThetaOddHarmonicQuadrature

/-! Uniform half-shifted logarithmic asymptotics of the ordinary harmonic numbers. -/
namespace Arxiv.«2501.03234».ThetaCenteredHarmonicNumbers
open Finset Filter Real
open scoped Topology
noncomputable section

def difference (n : ℕ) := (harmonic n:ℝ)-log ((n:ℝ)+1/2)

theorem limit : Tendsto difference atTop (𝓝 eulerMascheroniConstant) := by
  have hh : ∀ n : ℕ,0<n → difference n≤(harmonic n:ℝ)-log n := by
    intro n hn;dsimp [difference]
    linarith only [log_le_log (by exact_mod_cast hn : (0:ℝ)<n) (by linarith : (n:ℝ)≤n+1/2)]
  have hl : ∀ n : ℕ,(harmonic n:ℝ)-log ((n:ℝ)+1)≤difference n := by
    intro n;dsimp [difference]
    linarith only [log_le_log (by positivity : 0<(n:ℝ)+1/2) (by linarith : (n:ℝ)+1/2≤n+1)]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_harmonic_sub_log_add_one tendsto_harmonic_sub_log
    (Eventually.of_forall hl) ((eventually_gt_atTop (0:ℕ)).mono hh)

theorem increment (n : ℕ) :
    |difference (n+1)-difference n|≤1/((n:ℝ)+1)^2-1/((n:ℝ)+2)^2 := by
  let v := (n:ℝ)+1
  let z := 1/(2*v)
  have hv : 1≤v := by dsimp [v];linarith only [Nat.cast_nonneg n (α:=ℝ)]
  have hv₀ : 0<v := by linarith
  have hz : 0<z := by dsimp [z];positivity
  have hl : z≤1/2 := by dsimp [z];gcongr;linarith only [hv]
  have ha := sum_range_sub_log_div_le (show |z|<1 by rw [abs_of_pos hz];linarith) 1
  have he : (1+z)/(1-z)=(v+1/2)/(v-1/2) := by
    rw [div_eq_div_iff (by linarith : 1-z≠0) (by linarith : v-1/2≠0)]
    dsimp [z];field_simp
  rw [he,log_div (by linarith) (by linarith),abs_of_pos hz] at ha
  simp only [sum_range_one,Nat.cast_zero,mul_zero,zero_add,pow_one,div_one] at ha
  have hb : z^3/(1-z^2)≤2*z^3 := by
    have H := mul_self_le_mul_self hz.le hl
    rw [div_le_iff₀ (by nlinarith only [H] : 0<1-z^2)]
    nlinarith only [mul_le_mul_of_nonneg_left H (show 0≤z^3 by positivity),pow_nonneg hz.le 3]
  have hd : 4*z^3≤1/v^2-1/(v+1)^2 := by
    dsimp [z];field_simp;nlinarith only [hv,sq_nonneg v]
  have h := mul_le_mul_of_nonneg_left (ha.trans hb) (show 0≤(2:ℝ) by norm_num)
  have h' : 2*|1/2*(log (v+1/2)-log (v-1/2))-z|≤4*z^3 := h.trans_eq (by ring)
  rw [←abs_of_pos (by norm_num : (0:ℝ)<2),←abs_mul] at h'
  norm_num only [abs_of_pos (by norm_num : (0:ℝ)<2)] at h'
  have hfull := h'.trans hd
  rw [←abs_neg] at hfull
  unfold difference
  rw [harmonic_succ];push_cast
  have hn : (n:ℝ)+1/2=v-1/2 := by dsimp [v];ring
  have hv' : (n:ℝ)+2=v+1 := by dsimp [v];ring
  rw [hn,hv']
  apply le_trans _ hfull
  apply le_of_eq;congr 1
  have hrat : 2*z=v⁻¹ := by dsimp [z];field_simp
  change (harmonic n:ℝ)+v⁻¹-log (v+1/2)-((harmonic n:ℝ)-log (v-1/2))= _
  linarith only [hrat]

theorem original (n : ℕ) : |difference n-eulerMascheroniConstant|≤1/((n:ℝ)+1)^2 := by
  have bounds (k : ℕ) (hk : n≤k) : |difference k-difference n|≤1/((n:ℝ)+1)^2-1/((k:ℝ)+1)^2 := by
    induction k,hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have h := (abs_sub_le (difference (k+1)) (difference k) (difference n)).trans (add_le_add (increment k) ih)
      apply h.trans_eq
      push_cast
      rw [show (k:ℝ)+1+1=k+2 by ring]
      ring
  rw [abs_sub_comm];apply le_of_tendsto ((limit.sub_const (difference n)).abs)
  filter_upwards [eventually_ge_atTop n] with k hk
  apply (bounds k hk).trans
  linarith only [show 0≤1/((k:ℝ)+1)^2 by positivity]

#print axioms original
end
end Arxiv.«2501.03234».ThetaCenteredHarmonicNumbers
