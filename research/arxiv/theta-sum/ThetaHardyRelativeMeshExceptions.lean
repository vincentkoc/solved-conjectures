import ThetaHardyRelativeMeshEnergy

/-! A single counting estimate for bad relative reciprocal charge at all large mesh nodes. -/
noncomputable section
open Finset Real
namespace Arxiv.«2501.03234».ThetaHardyRelativeMeshExceptions
open ThetaHardyRelativeMeshEnergy ThetaHardyRelativeMeshWeights
open ThetaHardyUniformMeshEnergy (node)

def bad (k J K : ℕ) (η : ℝ) := by
  classical
  exact (sample k).filter fun p =>
    ∃ j∈Ico J (k+1),∃ q≤K,η*((j:ℝ)+1)≤|node j q p|

lemma mem_bad {k J K p : ℕ} {η : ℝ} : p∈bad k J K η ↔ p∈sample k ∧
    ∃ j∈Ico J (k+1),∃ q≤K,η*((j:ℝ)+1)≤|node j q p| := by
  classical
  simp only [bad,mem_filter]

theorem original (K : ℕ) {η : ℝ} (e : 0<η) : ∃ C : ℝ,0≤C ∧ ∀ k J : ℕ,2≤k → 0<J →
    ((bad k J K η).card:ℝ)≤C*(factor k/(J:ℝ)+4*endpoint k) := by
  classical
  obtain ⟨B,b,est⟩ := ThetaHardyRelativeMeshEnergy.original K
  refine ⟨B/η^2,by positivity,?_⟩
  intro k J h pos
  let total (p : ℕ) := ∑ j∈Ico J (k+1),weight j*(∑ q∈range (K+1),(node j q p)^2)
  have bound (p) (m : p∈bad k J K η) : η^2≤total p := by
    obtain ⟨_,j,mem,q,qk,hit⟩ := mem_bad.mp m
    have sq := pow_le_pow_left₀ (by positivity : (0:ℝ)≤η*((j:ℝ)+1)) hit 2
    rw [sq_abs,mul_pow] at sq
    have up : η^2≤weight j*(node j q p)^2 := by
      rw [weight,one_div,←div_eq_inv_mul,le_div_iff₀ (by positivity)]
      exact sq
    have qr : (node j q p)^2≤∑ z∈range (K+1),(node j z p)^2 :=
      single_le_sum (fun z _ => sq_nonneg (node j z p)) (mem_range.mpr (Nat.lt_succ_of_le qk))
    exact (up.trans (mul_le_mul_of_nonneg_left qr (nonneg j))).trans
      (single_le_sum (s:=Ico J (k+1)) (fun i _ => mul_nonneg (nonneg i) (sum_nonneg (s:=range (K+1)) fun z _ => sq_nonneg (node i z p))) mem)
  have sum := sum_le_sum (s:=bad k J K η) bound
  rw [sum_const,nsmul_eq_mul] at sum
  have cost := sum.trans (sum_le_sum_of_subset_of_nonneg (show bad k J K η⊆sample k from fun _ m => (mem_bad.mp m).1) (fun p _ _ =>
    show 0≤total p from sum_nonneg fun j _ => mul_nonneg (nonneg j) (sum_nonneg fun _ _ => sq_nonneg _)))
  have eq : (∑ p∈sample k,total p)=energy k J K := by
    unfold total energy
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [←mul_sum,sum_comm]
  rw [eq] at cost
  have U := cost.trans (est k J h pos)
  rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos e)]
  exact U

end Arxiv.«2501.03234».ThetaHardyRelativeMeshExceptions
#print axioms Arxiv.«2501.03234».ThetaHardyRelativeMeshExceptions.original
