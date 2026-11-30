import EmirpReversalBlocks
import EmirpPrimeBlockCounts

/-! Prime counts in rectangles prescribing both the leading and reversed leading digits. -/
namespace Emirp.Orientation
open Finset Filter Real
open scoped Topology

theorem rectangular_count {u v r : ℕ} (lo : 10^r ≤ u) (hi : u < 10^(r+1))
    (vhi : v < 10^(r+1)) (h : ℕ) :
    block (fun n => reverse10 n/10^h=v) (u*10^h) ((u+1)*10^h) =
    block (fun n => n % 10^(r+1)=flip (r+1) v) (u*10^h) ((u+1)*10^h) := by
  classical
  unfold block
  apply congrArg Finset.card
  ext n
  simp only [mem_filter,mem_Ico]
  by_cases win : u*10^h ≤ n ∧ n < (u+1)*10^h
  · have lower : 10^(r+h) ≤ n := by
      rw [pow_add]
      exact (Nat.mul_le_mul_right _ lo).trans win.1
    have upper : n < 10^((r+h)+1) := by
      rw [show r+h+1=r+1+h by omega,pow_add]
      exact win.2.trans_le (Nat.mul_le_mul_right _ hi)
    have len : ((10:ℕ).digits n).length = (r+1)+h := by
      have := block_length lower upper
      omega
    rw [prefix_cell len vhi]
  · simp [win]

theorem rectangular_limit (ap : ProgressionCounts) {u v r : ℕ}
    (lo : 10^r ≤ u) (hi : u < 10^(r+1)) (vhi : v < 10^(r+1))
    (unit : (flip (r+1) v).Coprime (10^(r+1))) :
    Tendsto (fun h : ℕ => (block (fun n => reverse10 n/10^h=v)
      (u*10^h) ((u+1)*10^h):ℝ)*log (10^h:ℕ)/(10^h:ℕ))
      atTop (𝓝 (1/((10^(r+1):ℕ).totient:ℝ))) := by
  have counts := ap _ _ (by positivity) (flip_bound vhi) unit
  have uPos : 0<u := (pow_pos (by decide : 0<(10:ℕ)) _).trans_le lo
  have limit := (scaled_block counts (a:=u) (b:=u+1) uPos (Nat.le_succ u)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(10:ℕ)))
  simpa only [rectangular_count lo hi vhi,Function.comp_def,Nat.cast_add,Nat.cast_one,
    add_sub_cancel_left,one_mul] using limit

#print axioms Emirp.Orientation.rectangular_count
#print axioms Emirp.Orientation.rectangular_limit

end Emirp.Orientation
