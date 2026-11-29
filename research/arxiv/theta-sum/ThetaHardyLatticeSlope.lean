import ThetaHardyLatticeEnvelope
import ThetaHardyLatticeIncrements
import ThetaHardyProfileBoundaryValues

/-! Bounds for each extrapolation increment against an almost surely summable residual envelope. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyLatticeSlope
open ThetaHardyLatticeEnvelope ThetaHardyLatticeIncrements ThetaHardyBinomialWeights ThetaHardyEndpointWeights
open ThetaHardyEndpointBlocks ThetaHardyMellinKernel ThetaHardyProfileBoundaryValues

lemma decrement_bound {d : ℝ} (hd : 0<d) (n : ℕ) :
    decrement d (n+1)≤((exp d+2)*d)*frequency n^(-1-d) := by
  have B := ThetaHardyMellinKernel.estimate (z:=(d:ℂ)) (a:=d) (B:=d) (by simp)
    (by simp [Real.norm_eq_abs,abs_of_pos hd]) n
  simp only [kernel,mode_real,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at B
  exact (le_abs_self _).trans B

lemma derivative {d : ℝ} (hd : 0<d) {n : ℕ} (hn : 0<n) (k : ℕ) :
    step (k+1) d n≤decrement d n*(↑(k+1):ℝ)*loss d (n+1)^k := by
  let u := loss d n
  let v := loss d (n+1)
  have eu : v-u=decrement d n := by dsimp [u,v,loss,decrement];ring
  have du := dec_nn hd.le hn
  have uv : u≤v := sub_nonneg.mp (eu.symm ▸ du)
  have pv := loss_bounds hd.le (Nat.succ_pos n)
  have pu := loss_bounds hd.le hn
  have B := abs_pow_sub_pow_le v u (k+1)
  rw [abs_of_nonneg (pow_le_pow_left₀ pu.1 uv (k+1) |> sub_nonneg.mpr),eu,abs_of_nonneg du,
    abs_of_nonneg pu.1,abs_of_nonneg pv.1,max_eq_left uv,Nat.add_sub_cancel] at B
  exact (step_eq (k+1) d n).le.trans B

lemma power_decomposition {d t : ℝ} {x : ℝ} (hx : 0<x) :
    x^(-1-d)=x^(-1+t)*x^(-(d+t)) := by rw [←rpow_add hx];congr 1;ring

lemma exponent {d t : ℝ} (hd : 0<d) : -((d+t)/d)= -1+(-(t/d)) := by field_simp;ring

theorem saving {d t : ℝ} (hd : 0<d) (ht : 0<t) :
    ∃ B : ℝ,0<B ∧ ∀ {k : ℕ},0<k → ∀ n : ℕ,
      step (k+1) d (n+1)≤B*(k:ℝ)^(-(t/d))*frequency n^(-1+t) := by
  let C := (2:ℝ)^(d+t)*((d+t)/d)^((d+t)/d)
  have bC : 0<C := mul_pos (rpow_pos_of_pos (by norm_num) _) (rpow_pos_of_pos (div_pos (add_pos hd ht) hd) _)
  let L := (exp d+2)*d
  have bL : 0<L := by dsimp [L];positivity
  refine ⟨2*L*C,by positivity,?_⟩
  intro k hk n
  have W := derivative hd (Nat.succ_pos n) k
  have S := decrement_bound hd n
  have P := layer (add_pos hd ht) hd (Nat.succ_pos n) hk
  let v := loss d (n+1+1)^k
  have nn : 0≤v := pow_nonneg (loss_bounds hd.le (Nat.succ_pos _)).1 _
  have kp : 0<(k:ℝ) := Nat.cast_pos.mpr hk
  have k2 : (↑(k+1):ℝ)≤2*(k:ℝ) := by exact_mod_cast (by omega : k+1≤2*k)
  have xp := ThetaHardyMellinKernel.pos n
  rw [power_decomposition (d:=d) (t:=t) xp] at S
  change (↑(n+1):ℝ)^(-(d+t))*v≤C*(k:ℝ)^(-((d+t)/d)) at P
  rw [Nat.cast_add,Nat.cast_one,←frequency] at P
  calc _ ≤ (L*(frequency n^(-1+t)*frequency n^(-(d+t))))*(2*(k:ℝ))*v :=
         W.trans (mul_le_mul_of_nonneg_right (mul_le_mul S k2 (Nat.cast_nonneg _) (by positivity)) nn)
       _ = (L*frequency n^(-1+t)*(2*(k:ℝ)))*(frequency n^(-(d+t))*v) := by ring
       _ ≤ (L*frequency n^(-1+t)*(2*(k:ℝ)))*(C*(k:ℝ)^(-((d+t)/d))) :=
         mul_le_mul_of_nonneg_left P (by positivity)
       _ = _ := by rw [exponent hd,rpow_add kp,rpow_neg_one];field_simp

#print axioms derivative
#print axioms saving
end Arxiv.«2501.03234».ThetaHardyLatticeSlope
