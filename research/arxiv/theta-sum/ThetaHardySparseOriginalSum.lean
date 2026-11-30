import ThetaHardySparseReconstruction

/-! An ordinary prime-density reconstruction of the canonical sum from its extreme original rows. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardySparseOriginalSum
open ThetaHardyDoubleLogCutoff (height)
open ThetaHardySparseReconstruction (subtotal offset error)
open ThetaNaturalPrimeMeans (primeMean)

def complement (p : ℕ) := ((S p:ℝ)-subtotal p)/p-log ((p:ℝ)/(height p:ℝ))/2-offset

lemma original_at {p : ℕ} (pos : 0<p) : complement p=error p := by
  have h : 0<height p := Nat.succ_pos _
  simp only [complement,error,ThetaCharacterPrimeMeans.residual,
    log_div (Nat.cast_ne_zero.mpr pos.ne') (Nat.cast_ne_zero.mpr h.ne'),sub_div]
  ring

theorem mean_square : Tendsto (fun X : ℕ => (∑ p∈Nat.primesLE X,(complement p)^2)/(X.primeCounting:ℝ)) atTop (𝓝 0) := by
  apply ThetaHardySparseReconstruction.original.congr
  intro X
  unfold primeMean
  congr 1
  apply sum_congr rfl
  intro p m
  rw [original_at (Nat.prime_of_mem_primesLE m).pos]

theorem density {ε : ℝ} (he : 0<ε) : Tendsto (fun X : ℕ =>
    (((Nat.primesLE X).filter fun p => ε≤|complement p|).card:ℝ)/(X.primeCounting:ℝ)) atTop (𝓝 0) := by
  let f (p : ℕ) : ℝ := if ε≤|complement p| then 1 else 0
  have bound (p : ℕ) : f p≤(1/ε^2)*(complement p)^2 := by
    unfold f
    split_ifs with q
    · have v := mul_self_le_mul_self he.le q
      rw [←sq,←sq,sq_abs] at v
      rw [one_div,←div_eq_inv_mul,le_div_iff₀ (sq_pos_of_pos he),one_mul]
      exact v
    · positivity
  have lim := mean_square.const_mul (1/ε^2)
  rw [mul_zero] at lim
  apply squeeze_zero (fun _ => by positivity) _ lim
  intro X
  have z := ThetaPrimeLaw.mean_mono bound X
  rw [ThetaHardySparseEnergy.mul_mean] at z
  change primeMean f X≤_ at z
  have m : primeMean f X=(((Nat.primesLE X).filter fun p => ε≤|complement p|).card:ℝ)/(X.primeCounting:ℝ) := by
    simp only [primeMean,f,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rwa [←m]

end Arxiv.«2501.03234».ThetaHardySparseOriginalSum
#print axioms Arxiv.«2501.03234».ThetaHardySparseOriginalSum.mean_square
#print axioms Arxiv.«2501.03234».ThetaHardySparseOriginalSum.density
