import ThetaHardyHaarFrequency
import ThetaHardyFrequencyWindow
import ThetaHardyDampingSelection

/-! Near-inverse-frequency decay for the signed Hardy prime-law characteristic function. -/
noncomputable section
open Real Filter
namespace Arxiv.«2501.03234».ThetaHardyFourierDecay
open ThetaHardyHaarFrequency ThetaHardyFrequencyWindow ThetaHardyDampingSelection
open ThetaHardyPrimeDamping ThetaHardyIndependentShifts ThetaHardyPrimeLinearization
open ThetaHardyOrbitDisplacement ThetaHardyFlipTerms ThetaProfiniteUnits

theorem decay {d : ℝ} (hd : 0<d) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ t : ℝ in atTop, ‖frequency d t‖≤C*(1+log t)^2/t := by
  obtain ⟨ρ,P,hρ,hρ₁,hP⟩ := damping hd (minimum_pos d)
  let r := max ρ (1/2:ℝ)
  have rpos : 0<r := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_right ..)
  have rl : r<1 := max_lt hρ₁ (by norm_num)
  have L := Real.log_neg rpos rl
  let K := -(log r)⁻¹
  have Kp : 0<K := neg_pos.mpr (inv_lt_zero.mpr L)
  let A := 1+K
  have Ap : 0<A := by dsimp [A];positivity
  have Bp : 0<budget d := by linarith only [two_le d]
  refine ⟨1+budget d*A^2,by positivity,?_⟩
  filter_upwards [(grows hd).eventually (room Kp (by linarith : 0<1+d)),(grows hd).eventually_ge_atTop P,
    eventually_ge_atTop (1:ℝ)] with t available cutoff ht
  have tp : 0<t := by linarith
  have lg := log_nonneg ht
  let m := ⌈K*log t⌉₊
  obtain ⟨l,length,nodup,sel⟩ := select _ m (available t ht (radius_power hd ht))
  have bands (p : Prime) (mem : p∈l) := window hd ht (sel p mem).1.le (sel p mem).2
  have damp (x : G) (p : Prime) (mem : p∈l) :
      ‖single (fun c => wave (t*displacement d x c)) p‖≤r := by
    exact (hP p.1 (le_trans cutoff (sel p mem).1.le) p.2 t (bands p mem).1 (bands p mem).2.1 x).trans (le_max_left ..)
  have H := bound hd (one_div_nonneg.mpr tp.le) tp.le rpos.le l nodup (fun p h => (bands p h).2.2) damp
  rw [length] at H
  have decay : r^m≤1/t := by
    calc
      r^m = r^(m:ℝ) := (rpow_natCast r m).symm
      _ ≤ r^(K*log t) := rpow_le_rpow_of_exponent_ge rpos rl.le (Nat.le_ceil _)
      _ = 1/t := by
        rw [rpow_def_of_pos rpos,show log r*(K*log t)= -log t by
          calc _ = -(log r*(log r)⁻¹)*log t := by dsimp only [K];ring
               _ = _ := by rw [mul_inv_cancel₀ L.ne];ring,
          exp_neg,exp_log tp,one_div]
  have M : (m:ℝ)≤A*(1+log t) := by
    have c := Nat.ceil_lt_add_one (mul_nonneg Kp.le lg)
    change (⌈K*log t⌉₊:ℝ)≤_
    dsimp [A];nlinarith only [Kp,lg,c]
  have M2 := pow_le_pow_left₀ (Nat.cast_nonneg m (α:=ℝ)) M 2
  apply H.trans
  apply (add_le_add decay (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left M2 (mul_nonneg Bp.le (sq_nonneg (1/t)))) tp.le)).trans
  have log1 : 1≤(1+log t)^2 := by nlinarith only [lg,sq_nonneg (log t)]
  calc
    _ = (1+budget d*A^2*(1+log t)^2)/t := by field_simp
    _ ≤ _ := by apply div_le_div_of_nonneg_right _ tp.le;linarith only [log1]

#print axioms decay
end Arxiv.«2501.03234».ThetaHardyFourierDecay
