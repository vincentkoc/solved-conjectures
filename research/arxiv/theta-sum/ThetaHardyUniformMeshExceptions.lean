import ThetaHardyUniformMeshEnergy

/-! One Chebyshev bound for every grid point at every dyadic product scale in the prime shell. -/
noncomputable section
open Finset Real
namespace Arxiv.«2501.03234».ThetaHardyUniformMeshExceptions
open ThetaHardyUniformPrimeShell ThetaHardyUniformMeshEnergy

def bad (k K : ℕ) (ε : ℝ) := (sample k).filter fun p => ∃ j≤k,∃ q≤K,ε*step k≤|node j q p|

theorem original (K : ℕ) {ε : ℝ} (he : 0<ε) : ∃ C : ℝ,0≤C ∧ ∀ k : ℕ,1<k →
    ((bad k K ε).card:ℝ)*(step k)^2≤C*(4:ℝ)^k := by
  classical
  obtain ⟨B,b,est⟩ := ThetaHardyUniformMeshEnergy.original K
  refine ⟨B/ε^2,by positivity,?_⟩
  intro k h
  let total (p : ℕ) := ∑ j∈range (k+1),∑ q∈range (K+1),(node j q p)^2
  have bound (p) (m : p∈bad k K ε) : (ε*step k)^2≤total p := by
    obtain ⟨_,j,jk,q,qk,large⟩ := mem_filter.mp m
    have t : 0≤ step k := by unfold step;push_cast;rw [log_pow];positivity
    have hit := pow_le_pow_left₀ (mul_nonneg he.le t) large 2
    rw [sq_abs] at hit
    have inside : (node j q p)^2≤∑ z∈range (K+1),(node j z p)^2 := single_le_sum
      (fun z _ => sq_nonneg (node j z p)) (mem_range.mpr (Nat.lt_succ_of_le qk))
    exact (hit.trans inside).trans (single_le_sum (fun i _ => sum_nonneg (fun z _ => sq_nonneg (node i z p)))
      (mem_range.mpr (Nat.lt_succ_of_le jk)))
  have sum := sum_le_sum (s:=bad k K ε) bound
  rw [sum_const,nsmul_eq_mul] at sum
  have cost := sum.trans (sum_le_sum_of_subset_of_nonneg (filter_subset ..)
    (fun p _ _ => show 0≤total p from sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))
  have eq : (∑ p∈sample k,total p)=energy k K := by
    unfold total energy
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [eq] at cost
  have U := cost.trans (est k h)
  rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos he)]
  nlinarith only [U]

end Arxiv.«2501.03234».ThetaHardyUniformMeshExceptions
#print axioms Arxiv.«2501.03234».ThetaHardyUniformMeshExceptions.original
