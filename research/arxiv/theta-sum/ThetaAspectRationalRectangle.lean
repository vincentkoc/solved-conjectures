import ThetaAspectNumeratorTail

/-! Harmonic linearization on the strict cone costs O(J² H_K/p), uniformly in its angle. -/
namespace Arxiv.«2501.03234».ThetaAspectRationalRectangle
open Finset Real ThetaReciprocalCutoff ThetaCotangentTriangle ThetaContractedThetaRows ThetaAspectNumeratorTail
noncomputable section

def rational (p Y J K : ℕ) : ℚ := ∑ j∈range J,∑ k∈range (min K (start j Y)),
  (reciprocalSign p (2*j+1) (2*k+1):ℚ)/((2*(j:ℚ)+1)*(2*(k:ℚ)+1))

theorem linear_error {p Y J K : ℕ} (hp : 0<p) (hY : 0<Y) (hJ : J≤p/2) :
    |rectangle p Y J K - (8*p/Real.pi^2)*(rational p Y J K : ℝ)| ≤
      4*(J:ℝ)^2*harmonic K/p := by
  let w (j : ℕ) := weight p (2*j+1)
  let a (j : ℕ) := linearWeight p (2*j+1)
  let s (j k : ℕ) : ℝ := reciprocalSign p (2*j+1) (2*k+1)
  have hp0 : 0<(p:ℝ) := by exact_mod_cast hp
  have he : (8*p/Real.pi^2)*(rational p Y J K : ℝ) =
      2/(p:ℝ)*∑ j ∈ range J, a j * ∑ k ∈ range (min K (start j Y)), a k*s j k := by
    dsimp [rational,a,s,linearWeight]
    push_cast; simp_rw [mul_sum]
    apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro k _
    field_simp; ring
  rw [he]
  change |2/(p:ℝ)*(∑ j ∈ range J, w j*∑ k ∈ range (min K (start j Y)), w k*s j k) - _| ≤ _
  rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0≤2/(p:ℝ)),← sum_sub_distrib]
  have hinner (j : ℕ) (hj : j ∈ range J) :
      |w j*∑ k ∈ range (min K (start j Y)), w k*s j k - a j*∑ k ∈ range (min K (start j Y)), a k*s j k| ≤ 2*J*(harmonic K : ℝ) := by
    simp only [mul_sum,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    rw [show (harmonic K:ℝ)=∑ i∈range K,((i:ℝ)+1)⁻¹ by simp [harmonic],mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono (min_le_left K (start j Y)))
      (fun k _ _ => show 0≤(2*(J:ℝ))*((k:ℝ)+1)⁻¹ by positivity))
    apply sum_le_sum; intro k hk
    have hk' := (mem_range.mp hk).trans_le ((min_le_right K (start j Y)).trans (ThetaContractedOddIndices.edges hY j).2.1)
    have hj' := mem_range.mp hj
    have hs : |s j k|=1 := by dsimp [s,reciprocalSign]; split_ifs <;> norm_num
    rw [← mul_assoc,← mul_assoc,← sub_mul,abs_mul,hs,mul_one]
    apply (product_error (by omega) (by omega) (by omega)).trans
    push_cast; rw [← div_eq_mul_inv]
    apply div_le_div₀ (by positivity) _ (by positivity) _
    · exact_mod_cast (show 2*j+1≤2*J by omega)
    · linarith [Nat.cast_nonneg (α := ℝ) k]
  apply (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs ..).trans (sum_le_sum hinner)) (by positivity)).trans
  simp only [sum_const,card_range,nsmul_eq_mul]; apply le_of_eq; ring

#print axioms linear_error
end
end Arxiv.«2501.03234».ThetaAspectRationalRectangle
