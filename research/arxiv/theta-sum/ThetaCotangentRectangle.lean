import ThetaReciprocalRowDivisors
import ThetaArithmeticRectangle

/-! Uniform rectangular truncation of the nondivisible part of the original theta sum. -/
namespace Arxiv.«2501.03234».ThetaCotangentRectangle
open Finset Real ThetaCotangentTriangle ThetaNondivisibleCone ThetaReciprocalCutoff
open ThetaArithmeticRectangle ThetaReciprocalRowDivisors ThetaRowDivisorIncidence ThetaHorizontalBlockMoment
noncomputable section

theorem strip_error {p J K : ℕ} [Fact p.Prime] (hJ : J≤p/2) (hK : K≤p/2) :
    |strip p J-rectangle p J K| ≤ 4*(p:ℝ)*(divisorMax p:ℝ)*(2*(harmonic (p/2):ℝ))^2/(2*K+1) := by
  have hp := (Fact.out : p.Prime)
  have hp' : 0<(p:ℝ) := by exact_mod_cast hp.pos
  let W := fun k => weight p (2*k+1)
  let g := fun u k => (nondivSign p u (2*k+1):ℝ)
  have ww (j : ℕ) (hj : j∈range J) :
      |W j*(∑ k∈Ico K (p/2),W k*g (2*j+1) k)| ≤
        2*(p:ℝ)^2/(2*K+1)*cost p (2*j+1) := by
    let u := 2*j+1
    have hul : u<p := by dsimp [u];have := mem_range.mp hj;omega
    have hu : u%2=1 := by dsimp [u];omega
    have huz : 0<u := by omega
    let : NeZero u := ⟨huz.ne'⟩
    have hu' : 0<(u:ℝ) := by exact_mod_cast huz
    have hc : p.Coprime u := hp.coprime_iff_not_dvd.mpr (fun h => hul.not_ge (Nat.le_of_dvd huz h))
    let D := 2*(u:ℝ)*cost p u
    have hd : 0≤D := by
      unfold D cost
      apply mul_nonneg (by positivity) (sum_nonneg fun x _ => by unfold pairWeight reciprocal;positivity)
    by_cases h : K<p/2
    · have hbound := weighted_abs (fun i => W (K+i)) (fun i => g u (K+i)) (n:=p/2-K) hd
        (by dsimp [W];apply (weight_pos (by omega) (by omega)).le)
        (by intro i hi;dsimp [W];apply (weight_pos (by omega) (by omega)).le)
        (by intro i hi;dsimp [W];apply weight_antitone <;> omega)
        (fun n _ => row hu hc hul.le K n)
      have hW : W j≤(p:ℝ)/u := weight_le huz hul
      have hWK : W (K+0)≤(p:ℝ)/(2*K+1) := by
        simpa [W] using weight_le (p:=p) (u:=2*K+1) (by omega) (by omega)
      rw [sum_Ico_eq_sum_range,abs_mul,abs_of_nonneg (show 0≤W j from (weight_pos huz hul).le)]
      apply (mul_le_mul hW (hbound.trans (mul_le_mul_of_nonneg_left hWK hd)) (abs_nonneg _) (div_nonneg hp'.le hu'.le)).trans_eq
      dsimp only [D];change (p:ℝ)/u*(2*u*cost p u*(p/(2*K+1)))=2*(p:ℝ)^2/(2*K+1)*cost p u
      field_simp
    · rw [Ico_eq_empty (by omega : ¬K<p/2),sum_empty,mul_zero,abs_zero]
      apply mul_nonneg (by positivity)
      exact sum_nonneg (fun x _ => by unfold pairWeight reciprocal;positivity)
  have hid : strip p J-rectangle p J K=2/(p:ℝ)*∑ j∈range J,W j*∑ k∈Ico K (p/2),W k*g (2*j+1) k := by
    unfold strip rectangle
    rw [←mul_sub,←sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [←mul_sub,←sum_range_add_sum_Ico _ hK,add_sub_cancel_left]
  rw [hid,abs_mul,abs_of_nonneg (show 0≤2/(p:ℝ) by positivity)]
  have hh := (abs_sum_le_sum_abs ..).trans (sum_le_sum ww)
  rw [←mul_sum] at hh
  have hc := incidence hp.two_le J
  apply (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left hc (by positivity))) (show 0≤2/(p:ℝ) by positivity)).trans_eq
  field_simp
  ring

#print axioms strip_error
end
end Arxiv.«2501.03234».ThetaCotangentRectangle
