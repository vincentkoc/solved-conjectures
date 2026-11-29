import ThetaHardyMeshExceptions
import ThetaHardySignedTailMoment

/-! A logarithmic threshold controls the centered signed masses simultaneously on a fixed finite mesh. -/
noncomputable section
open Finset Real
namespace Arxiv.«2501.03234».ThetaHardySignedTailExceptions
open ThetaHardyLabelMoment ThetaHardyMeshExceptions

def bad (X M K : ℕ) (ε : ℝ) := (Iic K).biUnion fun j => exceed X (fun n => weighted (j*M) (j*M) n) (ε*(1+log M))

theorem bound (K : ℕ) {ε : ℝ} (he : 0<ε) :
    ∃ B : ℝ,0≤B ∧ ∀ M X : ℕ,0<M → M^2≤X →
      ((bad X M K ε).card:ℝ)*(1+log M)^2≤B*X := by
  obtain ⟨C,c,mom⟩ := ThetaHardySignedTailMoment.bound
  let B := C*(1+(K:ℝ)^2)/ε^2
  refine ⟨(K+1:ℕ)*B,by dsimp [B];positivity,?_⟩
  intro M X m mx
  have l := log_nonneg (show (1:ℝ)≤M by exact_mod_cast m)
  have each (j : ℕ) (hj : j≤K) :
      ((exceed X (fun n => weighted (j*M) (j*M) n) (ε*(1+log M))).card:ℝ)*(1+log M)^2≤B*X := by
    have u := (moment X _ (show 0≤ε*(1+log M) by positivity)).trans (mom (j*M) X)
    have sq : ((j*M:ℕ):ℝ)^2≤(K:ℝ)^2*(X:ℝ) := by
      push_cast
      rw [mul_pow]
      exact mul_le_mul (by exact_mod_cast Nat.pow_le_pow_left hj 2) (by exact_mod_cast mx) (sq_nonneg _) (sq_nonneg _)
    have z := u.trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl (X:ℝ)) sq) c)
    apply le_of_mul_le_mul_right (a:=ε^2) _ (sq_pos_of_pos he)
    unfold B
    rw [div_mul_eq_mul_div,div_mul_cancel₀ _ (sq_pos_of_pos he).ne']
    nlinarith only [z]
  have union := card_biUnion_le (s:=Iic K) (t:=fun j => exceed X (fun n => weighted (j*M) (j*M) n) (ε*(1+log M)))
  have h : ((bad X M K ε).card:ℝ)≤∑ j∈Iic K,((exceed X (fun n => weighted (j*M) (j*M) n) (ε*(1+log M))).card:ℝ) := by exact_mod_cast union
  apply (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans
  rw [sum_mul]
  apply (sum_le_sum (s:=Iic K) (fun j hj => each j (mem_Iic.mp hj))).trans_eq
  simp [mul_assoc]

end Arxiv.«2501.03234».ThetaHardySignedTailExceptions
#print axioms Arxiv.«2501.03234».ThetaHardySignedTailExceptions.bound
