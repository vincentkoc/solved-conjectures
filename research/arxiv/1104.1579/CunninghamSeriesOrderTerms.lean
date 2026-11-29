import research.arxiv.«1104.1579».CunninghamSingularSeriesGrowth
import CunninghamSeriesLogRemainders

/-! The small-prime logarithm distinguishes primitive roots from proper orders.
Immediately above the chain length the remaining singularity is integrable. -/
namespace CunninghamChain.SeriesDeficit
open Finset Real BatemanHornConjecture

noncomputable abbrev rootCount (k p : ℕ) := OmegaP (chainForms 1 k) p

noncomputable def artinLog (p : ℕ) : ℝ :=
  if 2<p ∧ orderOf (2:ZMod p)=p-1 then log p else 0

noncomputable def linear (k p : ℕ) : ℝ := ((k:ℝ)-rootCount k p)/p

theorem small_error {k p : ℕ} (hk : 2≤k) (hp : p.Prime) (small : p≤k) :
    |localLog k p-((k:ℝ)*primeLog p-artinLog p)|≤log 2 := by
  have pp : 0<(p:ℝ) := by exact_mod_cast hp.pos
  rw [localLog,show ∀ a b c : ℝ, a+b-(a-c)=b+c by intros;ring]
  by_cases two : p=2
  · subst p
    rw [chainForms_omega_two (by omega)]
    have eq : 1-(↑(1:ℕ):ℝ)/(↑(2:ℕ):ℝ)=(2:ℝ)⁻¹ := by norm_num
    rw [eq,Real.log_inv]
    simp [artinLog,abs_of_nonneg (Real.log_nonneg (by norm_num : (1:ℝ)≤2))]
  have odd : 2<p := by have := hp.two_le;omega
  let : Fact p.Prime := ⟨hp⟩
  have hz : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff 2 p).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) odd)
  have hd := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hz)
  have hdle := Nat.le_of_dvd (by omega : 0<p-1) hd
  rw [chainForms_omega_odd k p odd,min_eq_right (by omega)]
  by_cases full : orderOf (2:ZMod p)=p-1
  · rw [show artinLog p=log p by simp [artinLog,odd,full],full,Nat.cast_sub (by omega : 1≤p),Nat.cast_one]
    rw [show 1-((p:ℝ)-1)/p=(p:ℝ)⁻¹ by field_simp;ring]
    simp [Real.log_inv,Real.log_nonneg (by norm_num : (1:ℝ)≤2)]
  have half : 2*orderOf (2:ZMod p)≤p-1 := by
    obtain ⟨m,hm⟩ := hd
    have hm2 : 2 ≤ m := by
      by_contra! h
      interval_cases m <;> simp_all
    calc 2*orderOf (2:ZMod p) ≤ m*orderOf (2:ZMod p) := Nat.mul_le_mul_right _ hm2
         _ = p-1 := by rw [hm,Nat.mul_comm]
  have h2 : 2*orderOf (2:ZMod p)≤p := by omega
  have hreal : 2*(orderOf (2:ZMod p):ℝ)≤p := by exact_mod_cast h2
  have lower : (2:ℝ)⁻¹≤1-(orderOf (2:ZMod p):ℝ)/p := by
    rw [le_sub_comm,div_le_iff₀ pp];linarith
  have upper : 1-(orderOf (2:ZMod p):ℝ)/p≤1 := sub_le_self _ (by positivity)
  have hl := Real.log_le_log (by norm_num : 0<(2:ℝ)⁻¹) lower
  rw [Real.log_inv] at hl
  simp only [artinLog,if_neg (show ¬(2<p ∧ orderOf (2:ZMod p)=p-1) from fun h => full h.2),add_zero]
  rw [abs_of_nonpos (Real.log_nonpos (by linarith) upper)]
  linarith

theorem near_error {k p : ℕ} (hk : 2≤k) (hp : p.Prime) (big : k<p) :
    |localLog k p-linear k p|≤3-log (1-(k:ℝ)/p) := by
  have pp : 0<(p:ℝ) := by exact_mod_cast hp.pos
  have kp : (k:ℝ)<p := by exact_mod_cast big
  have v : (rootCount k p:ℝ)≤k := by exact_mod_cast (roots_bounds hk hp).2
  have vp := div_le_div_of_nonneg_right v pp.le
  have pos : 0<1-(k:ℝ)/p := sub_pos.mpr ((div_lt_one pp).mpr kp)
  have lo := Real.log_le_log pos (sub_le_sub_left vp 1)
  have hi := Real.log_nonpos (by linarith : 0≤1-(rootCount k p:ℝ)/p)
    (sub_le_self 1 (by positivity : 0≤(rootCount k p:ℝ)/p))
  have loss := Real.log_nonpos pos.le (sub_le_self 1 (by positivity : 0≤(k:ℝ)/p))
  have base : 0≤primeLog p := neg_nonneg.mpr (Real.log_nonpos
    (sub_nonneg.mpr ((div_le_one pp).mpr (by exact_mod_cast hp.one_le))) (sub_le_self 1 (by positivity)))
  have kl := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) base
  have ku := mul_le_mul_of_nonneg_left (primeLog_upper hp) (Nat.cast_nonneg (α:=ℝ) k)
  have cap : (k:ℝ)*(2*(p:ℝ)⁻¹)≤2 := by
    rw [mul_left_comm,←div_eq_mul_inv];linarith [(div_le_one pp).mpr kp.le]
  have lpos := div_nonneg (sub_nonneg.mpr v) pp.le
  have lcap : ((k:ℝ)-rootCount k p)/p≤1 := (div_le_one pp).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) (rootCount k p)])
  change |(k:ℝ)*primeLog p+log (1-(rootCount k p:ℝ)/p)-((k:ℝ)-rootCount k p)/p|≤_
  rw [abs_le];constructor <;> linarith

theorem large_error {k p : ℕ} (hk : 2≤k) (hp : p.Prime) (big : 2*k≤p) :
    |localLog k p-linear k p|≤4*((k:ℝ)/p)^2 := by
  simpa [localLog,primeLog,linear,rootCount,neg_mul] using
    tail_linearization (k:=(k:ℝ)) (p:=(p:ℝ)) (by exact_mod_cast (by omega : 1≤k))
      (Nat.cast_nonneg (α:=ℝ) (rootCount k p)) (by exact_mod_cast (roots_bounds hk hp).2)
      (by exact_mod_cast big)

#print axioms small_error
#print axioms near_error
#print axioms large_error
end CunninghamChain.SeriesDeficit
