import ThetaHardyMassExceptions

/-! Outside a single small exceptional set, the count and mass bounds hold simultaneously at all intermediate depths. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyMaximalCutoffs
open ThetaHardyFullCharge ThetaHardyMeshExceptions ThetaHardyMassExceptions ThetaOddHyperbolaCount

def bad (X M K : ℕ) (η : ℝ) := countBad X M K ∪ massBad X M K η

theorem size (K : ℕ) {η : ℝ} (he : 0<η) : ∃ B : ℝ,0≤B ∧ ∀ M X : ℕ,0<M → M^2≤X →
    ((bad X M K η).card:ℝ)*(1+log M)^2≤B*X := by
  obtain ⟨A,hA,c⟩ := ThetaHardyMeshExceptions.bound K
  obtain ⟨D,hD,m⟩ := ThetaHardyMassExceptions.bound K he
  refine ⟨A+D,add_nonneg hA hD,?_⟩
  intro M X hm hx
  have cards : ((bad X M K η).card:ℝ)≤(countBad X M K).card+(massBad X M K η).card := by
    exact_mod_cast card_union_le (countBad X M K) (massBad X M K η)
  have v := mul_le_mul_of_nonneg_right cards (sq_nonneg (1+log (M:ℝ)))
  rw [add_mul] at v ⊢
  exact v.trans (add_le_add (c M X hm hx) (m M X hm hx))

theorem good (K : ℕ) (η : ℝ) : ∀ᶠ M : ℕ in atTop,∀ X n H : ℕ,n<X → M≤H → H≤K*M →
    n∉bad X M K η → |countCharge n H|≤2*scale M ∧
      |massCharge n H|≤η*(1+log M)^2+(1+log M) := by
  filter_upwards [ThetaHardyChargeMesh.mesh K,ThetaHardyMassMesh.mesh K,eventually_gt_atTop 0]
    with M hc hm pos X n H nx ml hi hn
  have le : H/M≤K := (Nat.div_le_div_right hi).trans_eq (Nat.mul_div_cancel K pos)
  have adm : n∉countBad X M K ∧ n∉massBad X M K η := by simpa [bad] using hn
  have c : |countCharge n (H/M*M)|< scale M := lt_of_not_ge fun v => adm.1
    (mem_biUnion.mpr ⟨H/M,mem_Iic.mpr le,mem_filter.mpr ⟨mem_range.mpr nx,v⟩⟩)
  have d : |massCharge n (H/M*M)|<η*(1+log M)^2 := lt_of_not_ge fun v => adm.2
    (mem_biUnion.mpr ⟨H/M,mem_Iic.mpr le,mem_filter.mpr ⟨mem_range.mpr nx,v⟩⟩)
  have tri (x y : ℝ) : |x|≤|x-y|+|y| := by simpa using abs_add_le (x-y) y
  exact ⟨by linarith only [tri (countCharge n H) (countCharge n (H/M*M)),hc n H hi,c],
    by linarith only [tri (massCharge n H) (massCharge n (H/M*M)),hm n H ml hi,d]⟩

end Arxiv.«2501.03234».ThetaHardyMaximalCutoffs
#print axioms Arxiv.«2501.03234».ThetaHardyMaximalCutoffs.size
#print axioms Arxiv.«2501.03234».ThetaHardyMaximalCutoffs.good
