import ThetaHardyMassVariance

/-! The incomplete-period endpoint for the reciprocal hyperbola is quadratic in the product cutoff. -/
noncomputable section
open Finset Real
namespace Arxiv.«2501.03234».ThetaHardyHarmonicEndpoint

def majorant : ℝ := ∑' i : ℕ,((i:ℝ)+1)⁻¹^2

lemma sumsq : Summable (fun i : ℕ => ((i:ℝ)+1)⁻¹^2) := by
  have H := (Real.summable_nat_pow_inv.mpr (by decide : 1<2)).comp_injective Nat.succ_injective
  simpa [Function.comp_def,inv_pow] using H

theorem cost (H : ℕ) : (∑ d∈Icc 2 H,(harmonic (H/d):ℝ))≤H*majorant := by
  let f (i : ℕ) : ℝ := ((i:ℝ)+1)⁻¹
  have expand (d : ℕ) : (harmonic (H/d):ℝ)=∑ i∈range H,if i<H/d then f i else 0 := by
    have m : range (H/d)=(range H).filter fun i => i<H/d := by
      ext i
      simp only [mem_range,mem_filter]
      exact ⟨fun q => ⟨q.trans_le (Nat.div_le_self ..),q⟩,And.right⟩
    unfold harmonic
    push_cast
    rw [m,sum_filter]
  have bound (i : ℕ) : (∑ d∈Icc 2 H,if i<H/d then f i else 0)≤(H:ℝ)*(f i)^2 := by
    let A := (Icc 2 H).filter fun d => i<H/d
    have incl : A⊆Icc 1 (H/(i+1)) := by
      intro d hd
      obtain ⟨mem,hit⟩ := mem_filter.mp hd
      have pos := (mem_Icc.mp mem).1
      have prod := (Nat.le_div_iff_mul_le (by omega : 0<d)).mp (show i+1≤H/d by omega)
      exact mem_Icc.mpr ⟨by omega,(Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [mul_comm] using prod)⟩
    have cnt : A.card≤H/(i+1) := by simpa [Nat.card_Icc] using card_le_card incl
    have hit : A.card*(i+1)≤H := (Nat.le_div_iff_mul_le (by omega)).mp cnt
    have r : (A.card:ℝ)*((i:ℝ)+1)≤H := by exact_mod_cast hit
    rw [←sum_filter]
    change (∑ _d∈A,f i)≤_
    rw [sum_const,nsmul_eq_mul]
    dsimp [f]
    have pos : 0<(i:ℝ)+1 := by positivity
    field_simp
    nlinarith only [r]
  rw [sum_congr rfl (fun d _ => expand d),sum_comm]
  apply (sum_le_sum (fun i _ => bound i)).trans
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (sumsq.sum_le_tsum _ (fun i _ => sq_nonneg _)) (Nat.cast_nonneg _)

end Arxiv.«2501.03234».ThetaHardyHarmonicEndpoint
#print axioms Arxiv.«2501.03234».ThetaHardyHarmonicEndpoint.cost
