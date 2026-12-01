import CubicTensorKoszulCore
import CubicTensorSliceElimination

/-! A simple three-tensor contributes at most two to the rank of its Koszul flattening. -/

set_option pp.fullNames true

open Matrix LinearMap

namespace Arxiv.«0805.3777».ExteriorRank

def skew (a : Axis → ℂ) : Matrix Axis Axis ℂ :=
  !![0, -a 2, a 1; a 2, 0, -a 0; -a 1, a 0, 0]

theorem skew_rank (a : Axis → ℂ) : (skew a).rank ≤ 2 := by
  by_cases ha : a=0
  · subst a
    have hz : skew 0 = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [skew]
    simp [hz]
  have hker : a ∈ ker (skew a).mulVecLin := by
    apply LinearMap.mem_ker.mpr
    funext i
    fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three,skew]
      <;> ring
  have hpos : 0 < Module.finrank ℂ (ker (skew a).mulVecLin) :=
    Module.finrank_pos_iff.mpr ⟨⟨⟨a,hker⟩,0,fun h => ha (congrArg Subtype.val h)⟩⟩
  have h := (skew a).mulVecLin.finrank_range_add_finrank_ker
  change (skew a).rank + _ = _ at h
  simp [Module.finrank_fintype_fun_eq_card] at h
  omega

def copies (c : Axis → ℂ) : Matrix Positions Axis ℂ := fun row i =>
  if row.1=i then c row.2 else 0

theorem pure_flatten (a b c : Axis → ℂ) :
    flatten (fun i j k => a i*b j*c k) = copies c * skew a * (copies b).transpose := by
  ext ⟨i,k⟩ ⟨j,u⟩
  fin_cases i <;> fin_cases j <;>
    simp [flatten,copies,skew,Matrix.mul_apply,Matrix.transpose_apply] <;> ring

theorem pure_flatten_rank (a b c : Axis → ℂ) :
    (flatten (fun i j k => a i*b j*c k)).rank ≤ 2 := by
  rw [pure_flatten]
  exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans (skew_rank a))

theorem add_rank_le (A B : Matrix Positions Positions ℂ) : (A+B).rank ≤ A.rank+B.rank := by
  calc
    _ ≤ Module.finrank ℂ (range A.mulVecLin ⊔ range B.mulVecLin : Submodule ℂ _) := by
      apply Submodule.finrank_mono
      rw [Matrix.mulVecLin_add]
      rintro x ⟨y,rfl⟩
      exact Submodule.add_mem_sup ⟨y,rfl⟩ ⟨y,rfl⟩
    _ ≤ _ := Submodule.finrank_add_le_finrank_add_finrank _ _

theorem sum_rank_le {I : Type*} (s : Finset I) (M : I → Matrix Positions Positions ℂ) :
    (∑ t ∈ s,M t).rank ≤ ∑ t ∈ s,(M t).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (add_rank_le _ _).trans (Nat.add_le_add_left ih _)

theorem flatten_bound {T : Axis → Axis → Axis → ℂ} {r : ℕ} (h : Presented T r) :
    (flatten T).rank ≤ 2*r := by
  obtain ⟨a,b,c,h⟩ := h
  let M (t : Fin r) := flatten (fun i j k => a t i*b t j*c t k)
  have he : flatten T = ∑ t, M t := by
    ext ⟨i,k⟩ ⟨j,u⟩
    fin_cases i <;> fin_cases j <;>
      simp [M,flatten,h,Matrix.sum_apply,Finset.sum_neg_distrib]
  rw [he]
  calc
    _ ≤ ∑ t, (M t).rank := sum_rank_le _ _
    _ ≤ ∑ _t : Fin r, 2 := Finset.sum_le_sum (fun t _ => pure_flatten_rank _ _ _)
    _ = _ := by simp [Nat.mul_comm]

theorem residual_rank (a b c d e f g : ℂ) :
    (flatten (residual a b c d e f g)).rank = 9 := by
  let M := flatten (residual a b c d e f g)
  have hi : Function.Injective M.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    exact fun x hx => kernel_zero _ _ _ _ _ _ _ x hx
  change Module.finrank ℂ (range M.mulVecLin) = 9
  rw [LinearMap.finrank_range_of_inj hi,Module.finrank_fintype_fun_eq_card]
  decide

#print axioms Arxiv.«0805.3777».ExteriorRank.skew_rank
#print axioms Arxiv.«0805.3777».ExteriorRank.pure_flatten_rank
#print axioms Arxiv.«0805.3777».ExteriorRank.flatten_bound
#print axioms Arxiv.«0805.3777».ExteriorRank.residual_rank

end Arxiv.«0805.3777».ExteriorRank
