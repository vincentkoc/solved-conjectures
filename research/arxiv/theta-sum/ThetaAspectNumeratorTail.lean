import ThetaAspectDenominatorTail
import ThetaReciprocalRowDivisors

/-! Uniform numerator truncation of the already restricted cotangent triangle. -/
namespace Arxiv.«2501.03234».ThetaAspectNumeratorTail
open Finset Real ThetaCotangentTriangle ThetaReciprocalCutoff ThetaContractedThetaRows
open ThetaReciprocalRowDivisors ThetaRowDivisorIncidence ThetaHorizontalBlockMoment
open ThetaNondivisibleCone (nondivSign)
noncomputable section

def rectangle (p Y J K : ℕ) := 2/(p:ℝ)*∑ j∈range J,weight p (2*j+1)*
  ∑ k∈range (min K (start j Y)),weight p (2*k+1)*(reciprocalSign p (2*j+1) (2*k+1):ℝ)

theorem strict {p Y j k : ℕ} (hY : 0<Y) (hk : k<start j Y) :
    nondivSign p (2*j+1) (2*k+1)=reciprocalSign p (2*j+1) (2*k+1) := by
  have h := hk.trans_le (ThetaContractedOddIndices.edges hY j).2.1
  have hn : ¬2*j+1∣2*k+1 := fun hd => by have := Nat.le_of_dvd (by omega : 0<2*k+1) hd;omega
  rw [nondivSign,if_neg hn]

theorem bound {p Y J K : ℕ} [Fact p.Prime] (hY : 0<Y) (hJ : J≤p/2) :
    |ThetaAspectDenominatorTail.strip p Y J-rectangle p Y J K| ≤
      4*(p:ℝ)*(divisorMax p:ℝ)*(2*(harmonic (p/2):ℝ))^2/(2*K+1) := by
  have hp := (Fact.out : p.Prime)
  have hp' : 0<(p:ℝ) := by exact_mod_cast hp.pos
  let W := fun k => weight p (2*k+1)
  let g := fun u k => (nondivSign p u (2*k+1):ℝ)
  have ww (j : ℕ) (hj : j∈range J) :
      |W j*(∑ k∈Ico K (start j Y),W k*g (2*j+1) k)| ≤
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
    have hs : start j Y≤j := (ThetaContractedOddIndices.edges hY j).2.1
    have hj₀ := mem_range.mp hj
    by_cases h : K < start j Y
    · have hbound := weighted_abs (fun i => W (K+i)) (fun i => g u (K+i)) (n:=start j Y-K) hd
        (by dsimp [W];apply (weight_pos (by omega) (by omega)).le)
        (by intro i hi;dsimp [W];apply (weight_pos (by omega) (by omega)).le)
        (by intro i hi;dsimp [W];apply weight_antitone <;> omega)
        (fun n _ => ThetaReciprocalRowDivisors.row hu hc hul.le K n)
      have hW : W j≤(p:ℝ)/u := weight_le huz hul
      have hWK : W (K+0)≤(p:ℝ)/(2*K+1) := by
        simpa [W] using weight_le (p:=p) (u:=2*K+1) (by omega) (by omega)
      rw [sum_Ico_eq_sum_range,abs_mul,abs_of_nonneg (show 0≤W j from (weight_pos huz hul).le)]
      apply (mul_le_mul hW (hbound.trans (mul_le_mul_of_nonneg_left hWK hd)) (abs_nonneg _) (div_nonneg hp'.le hu'.le)).trans_eq
      dsimp only [D];change (p:ℝ)/u*(2*u*cost p u*(p/(2*K+1)))=2*(p:ℝ)^2/(2*K+1)*cost p u
      field_simp
    · rw [Ico_eq_empty (by omega : ¬K < start j Y),sum_empty,mul_zero,abs_zero]
      apply mul_nonneg (by positivity)
      exact sum_nonneg (fun x _ => by unfold pairWeight reciprocal;positivity)
  have hid : ThetaAspectDenominatorTail.strip p Y J-rectangle p Y J K =
      2/(p:ℝ)*∑ j∈range J,W j*∑ k∈Ico K (start j Y),W k*g (2*j+1) k := by
    unfold ThetaAspectDenominatorTail.strip rectangle
    rw [←mul_sub,←sum_sub_distrib]
    congr 1
    apply sum_congr rfl;intro j _
    rw [←mul_sub];congr 1
    by_cases hs : K ≤ start j Y
    · rw [min_eq_left hs,←sum_Ico_eq_sub _ hs]
      apply sum_congr rfl;intro k hk
      rw [show g (2*j+1) k=(reciprocalSign p (2*j+1) (2*k+1):ℝ) by
        dsimp [g];rw [strict hY (mem_Ico.mp hk).2]]
    · rw [min_eq_right (by omega),sub_self,Ico_eq_empty_of_le (by omega),sum_empty]
  rw [hid,abs_mul,abs_of_nonneg (show 0≤2/(p:ℝ) by positivity)]
  have hh := (abs_sum_le_sum_abs ..).trans (sum_le_sum ww)
  rw [←mul_sum] at hh
  have hc := incidence hp.two_le J
  apply (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left hc (by positivity))) (show 0≤2/(p:ℝ) by positivity)).trans_eq
  field_simp
  ring


#print axioms strict
#print axioms bound
end
end Arxiv.«2501.03234».ThetaAspectNumeratorTail
