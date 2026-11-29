import HosoyaRoughGapCost

/-! Choose an integer sieve scale at a prescribed logarithmic interval budget. -/
namespace Arxiv.«2211.10788».RoughMultiples
open Real NeighborRoughGaps

def scaleBase : ℕ := 2^16384
def scaleCost : ℝ := 1000000000
noncomputable def logCost : ℝ := log scaleCost+2*log (scaleBase:ℝ)

set_option exponentiation.threshold 16384 in
theorem scale_base_large : 1<scaleBase := by
  unfold scaleBase
  exact Nat.one_lt_pow (by decide : 16384≠0) (by decide : 1<(2:ℕ))
theorem log_cost_pos : 0<logCost := by
  have a : 0<log scaleCost := log_pos (by norm_num [scaleCost])
  have b := log_pos (by exact_mod_cast scale_base_large : 1<(scaleBase:ℝ))
  unfold logCost;linarith

private theorem radius_scale (h : ℕ) : radius (2*h)=scaleBase^h := by
  rw [radius_power,scaleBase,←pow_mul];congr 1;ring

theorem choose_scale {x : ℝ} (xl : scaleCost*(scaleBase:ℝ)^2≤x) :
    ∃ h : ℕ, 2≤h ∧ log (gapLength (2*h):ℝ)≤x ∧
      x≤(scaleCost*(scaleBase:ℝ))*(radius (2*h):ℝ) ∧ log x≤logCost*h := by
  let Q := scaleBase
  let A := scaleCost
  let N := ⌊x/A⌋₊
  let h := Nat.log Q N
  have qp : 1<Q := scale_base_large
  have ap : 0<A := by norm_num [A,scaleCost]
  have qp' : 1<(Q:ℝ) := by exact_mod_cast qp
  have xlo : (Q:ℝ)^2≤x/A := by
    apply (le_div_iff₀ ap).mpr
    rw [mul_comm]
    exact xl
  have cap : Q^2≤N := Nat.le_floor (by exact_mod_cast xlo)
  have Np : 0<N := (pow_pos (by omega : 0<Q) 2).trans_le cap
  have hh : 2≤h := Nat.le_log_of_pow_le qp cap
  have p : Q^h≤N := Nat.pow_log_le_self _ Np.ne'
  have u : N+1≤Q^(h+1) := Nat.lt_pow_succ_log_self qp N
  have nlo : (N:ℝ)≤x/A := Nat.floor_le ((sq_nonneg (Q:ℝ)).trans xlo)
  have nhi : x/A<(N:ℝ)+1 := Nat.lt_floor_add_one _
  have ar : A*(radius (2*h):ℝ)≤x := by
    have pre : (Q^h:ℕ)≤N := p
    have rt : (radius (2*h):ℝ)≤x/A := (Nat.cast_le.mpr ((radius_scale h).le.trans pre)).trans nlo
    simpa only [mul_comm] using (le_div_iff₀ ap).mp rt
  refine ⟨h,hh,(gap_length_log (by omega : 2≤2*h)).trans ar,?_,?_⟩
  · have tcap : N+1≤Q*radius (2*h) := by rw [radius_scale];exact (pow_succ' Q h) ▸ u
    have tcap' : (N:ℝ)+1≤Q*radius (2*h) := by exact_mod_cast tcap
    have up := (div_le_iff₀ ap).mp (nhi.le.trans tcap')
    nlinarith only [up]
  · have upper : x ≤ A*(Q:ℝ)^(h+1) := by
      have realU : (N:ℝ)+1≤(Q:ℝ)^(h+1) := by exact_mod_cast u
      simpa only [mul_comm] using (div_le_iff₀ ap).mp (nhi.le.trans realU)
    have xp : 0<x := lt_of_lt_of_le (mul_pos ap (sq_pos_of_pos (by linarith : 0<(Q:ℝ)))) xl
    have logup := log_le_log xp upper
    rw [log_mul ap.ne' (pow_pos (by linarith : 0<(Q:ℝ)) _).ne',log_pow] at logup
    have Apos : 0≤log A := log_nonneg (by norm_num [A,scaleCost])
    have Qpos : 0≤log (Q:ℝ) := log_nonneg qp'.le
    have hr : (1:ℝ)≤h := by exact_mod_cast (by omega : 1≤h)
    change log x≤(log A+2*log (Q:ℝ))*h
    push_cast at logup
    nlinarith only [logup,mul_le_mul_of_nonneg_right hr Apos,mul_le_mul_of_nonneg_right hr Qpos]

#print axioms choose_scale
end Arxiv.«2211.10788».RoughMultiples
