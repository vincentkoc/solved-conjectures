import ThetaNegativeCompositeRuns
import ThetaNegativePeakScales

/-! Fixed-length blocks of nearly maximal negative theta values in short intervals. -/
namespace Arxiv.«2501.03234».ThetaNegativeCompositePeaks
open Filter Finset Real ThetaNegativeRunCRT ThetaNegativeRunBudget ThetaNegativeRunScales ThetaNegativePeakScales
open scoped Topology
noncomputable section

theorem peaks {s : ℕ} (hs : 0<s) {θ η : ℝ} (hθ : 0<θ) (ht : θ≤1) (hη : 0<η) (h : (s:ℝ)*η<θ*log 2) :
    ∀ᶠ X : ℕ in atTop,∃ n : ℕ,X<n ∧ Odd n ∧ (n+2*s:ℕ)≤(X:ℝ)+(X:ℝ)^θ ∧
      ∀ i<s,¬(n+2*i).Prime ∧ (S (n+2*i):ℝ)/(n+2*i:ℕ)≤ -exp (η*W X) := by
  have hs' : (0:ℝ)<s := by exact_mod_cast hs
  obtain ⟨P,hP,K,U,b,hK,hU,hb,hcost,hd⟩ := choose_parameters (show 0<(s:ℝ)*η/2 by positivity)
    (show (s:ℝ)*η/2<θ*log 2/2 by linarith)
  let a : ℝ := 2-1/(P:ℝ)
  let κ := η/2*K
  have hκ : 0<κ := by dsimp [κ];positivity
  have ha : 1<a := by
    have hpp : (1:ℝ)<P := by exact_mod_cast (show 1<P by omega)
    have hi := (div_lt_one (by positivity : (0:ℝ)<P)).mpr hpp
    dsimp [a];linarith
  have hgain : η<κ*log a := by change 2<K*log a at hd;dsimp [κ];nlinarith only [mul_lt_mul_of_pos_left hd hη]
  have hbudget : ((s:ℝ)*κ)*b<θ := by
    have hb' : 0<b := by linarith
    dsimp [κ];nlinarith only [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hU (mul_pos hs' hη)) hb',hcost]
  obtain ⟨D,_,B⟩ := capacity (mul_pos hs' hκ) hb P
  filter_upwards [B,peak_gain ha hη hgain,fit_count (c:=1) (by norm_num) hbudget hθ,
    room hκ 0 3 (by norm_num) (by norm_num),L_top.eventually_ge_atTop s,T_top.eventually_gt_atTop 0,
    eventually_ge_atTop 2] with X hB hG hfit hk₀ hL hT hx
  let k := ⌊κ*W X⌋₊
  have hLX : 0<L X := hs'.trans_le hL
  have hf : (k:ℝ)≤κ*W X := Nat.floor_le (by dsimp [W];positivity)
  have hk : 2≤k := by
    have h' := Nat.lt_floor_add_one (κ*W X)
    change κ*W X<(k:ℝ)+1 at h';simp only [zero_mul,zero_add] at hk₀
    exact_mod_cast (by linarith only [h',hk₀] : (2:ℝ)≤k)
  have hsk : ((s*k:ℕ):ℝ)*T X≤((s:ℝ)*κ)*L X := by
    dsimp [W] at hf;rw [←mul_div_assoc,le_div_iff₀ hT] at hf;push_cast
    linarith only [mul_le_mul_of_nonneg_left hf hs'.le]
  have hw := hB.2 (s*k) hsk
  obtain ⟨n,hn,hub,ho,fac⟩ := allocate hP hw.1 X
  have hlen := hfit _ (s*k) s hB.1 hw.2 (by simpa using hL)
  have hend : ((n+2*s:ℕ):ℝ)≤(X:ℝ)+(X:ℝ)^θ := by
    apply le_trans _ (add_le_add_right hlen (X:ℝ))
    exact_mod_cast (by omega : n+2*s≤X+(2*(ceiling D X)^(s*k)+2*s))
  refine ⟨n,hn,ho,hend,?_⟩
  intro i hi
  obtain ⟨z,hz,hz'⟩ := fac i hi
  have hir : n+2*i≤n+2*s := by omega
  have hm : 1<n+2*i := by omega
  have hmo : Odd (n+2*i) := by obtain ⟨v,hv⟩ := ho;exact ⟨v+i,by omega⟩
  have hsmall : n+2*i≤2*X := by
    have hp := rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤X by omega) : (1:ℝ)≤X) ht
    rw [rpow_one] at hp
    have H := (show ((n+2*i:ℕ):ℝ)≤((n+2*s:ℕ):ℝ) by exact_mod_cast hir).trans (hend.trans (add_le_add_right hp _))
    exact_mod_cast (by linarith only [H] : ((n+2*i:ℕ):ℝ)≤2*(X:ℝ))
  refine ⟨?_,ThetaCompositeFactorThreshold.below hm hmo (by omega : 2≤P) z hz' (exp_pos _).le (hz ▸ hG _ hm hsmall)⟩
  intro hp
  have hh : z⊆{n+2*i} := fun p hm => mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq (hz' p hm).1 hp).mp (hz' p hm).2.1)
  have hle := card_le_card hh;rw [card_singleton,hz] at hle;omega

#print axioms peaks
end
end Arxiv.«2501.03234».ThetaNegativeCompositePeaks
