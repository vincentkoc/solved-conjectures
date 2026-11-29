import ThetaUpperOpenRows

/-! Cotangent mass between a denominator and its Y-fold contraction. -/
namespace Arxiv.«2501.03234».ThetaContractedTriangleMesh
open Finset Real ThetaReciprocalCutoff ThetaCotangentTriangle ThetaNondivisibleCone
noncomputable section

theorem start {Y : ℕ} (hY : 0<Y) (j : ℕ) :
    2*j+1≤2*Y*(2*(j/Y)+1) := by
  have h := Nat.lt_mul_div_succ j hY
  nlinarith only [h,Nat.zero_le (Y*(j/Y))]

private theorem reciprocal_segment {j Y : ℕ} (hY : 0<Y) :
    ∑ k∈Ico (j/Y) j,1/((k:ℝ)+1)≤1+log (Y:ℝ) := by
  let a := j/Y
  have hY' : 0<(Y:ℝ) := Nat.cast_pos.mpr hY
  have hs (n : ℕ) : ∑ k∈range n,1/((k:ℝ)+1)=(harmonic n:ℝ) := by simp [harmonic,one_div]
  have he := sum_range_add_sum_Ico (fun k : ℕ => 1/((k:ℝ)+1)) (Nat.div_le_self j Y)
  rw [hs,hs] at he
  by_cases h : j=0
  · subst j;simp;linarith only [log_nonneg (by exact_mod_cast hY : (1:ℝ)≤Y)]
  have hj : 0<(j:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
  have ha : 0<(a:ℝ)+1 := by positivity
  have hJ : (j:ℝ)≤Y*((a:ℝ)+1) := by exact_mod_cast (Nat.lt_mul_div_succ j hY).le
  have hlog := log_le_log hj hJ
  rw [log_mul hY'.ne' ha.ne'] at hlog
  have hb := log_add_one_le_harmonic a
  push_cast at hb
  have hh := harmonic_le_one_add_log j
  dsimp [a] at *
  linarith only [he,hlog,hb,hh]

theorem cot_band {p j Y K : ℕ} (hj : j<p/2) (hY : 0<Y) (hK : j/Y≤K) :
    |∑ k∈Ico K j,weight p (2*k+1)*(nondivSign p (2*j+1) (2*k+1):ℝ)|
       ≤(p:ℝ)*(1+log (Y:ℝ)) := by
  apply (abs_sum_le_sum_abs ..).trans
  calc _ ≤ ∑ k∈Ico K j,(p:ℝ)*(1/((k:ℝ)+1)) := by
         apply sum_le_sum;intro k hk
         have hk' := (mem_Ico.mp hk).2
         have hW := weight_le (p:=p) (u:=2*k+1) (by omega) (by omega)
         have hs : |(nondivSign p (2*j+1) (2*k+1):ℝ)|≤1 := by
           unfold nondivSign reciprocalSign;split_ifs <;> norm_num
         rw [abs_mul,abs_of_nonneg (weight_pos (by omega) (by omega)).le]
         apply (mul_le_mul_of_nonneg_left hs (weight_pos (by omega) (by omega)).le).trans
         rw [mul_one];apply hW.trans
         rw [mul_one_div];apply div_le_div_of_nonneg_left (by positivity) (by positivity)
         push_cast;linarith only [Nat.cast_nonneg k (α:=ℝ)]
       _ = (p:ℝ)*∑ k∈Ico K j,1/((k:ℝ)+1) := (mul_sum ..).symm
       _ ≤ _ := by
         apply mul_le_mul_of_nonneg_left _ (by positivity)
         apply le_trans _ (reciprocal_segment (j:=j) hY)
         exact sum_le_sum_of_subset_of_nonneg (f:=fun k : ℕ => 1/((k:ℝ)+1)) (fun k hk => mem_Ico.mpr ⟨hK.trans (mem_Ico.mp hk).1,(mem_Ico.mp hk).2⟩)
           (fun k _ _ => by positivity)

#print axioms start
#print axioms cot_band
end
end Arxiv.«2501.03234».ThetaContractedTriangleMesh
