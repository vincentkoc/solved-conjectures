import Green53DyadicBlockingScales
import Green53MedianBlockingLaw

/-! # Codimension bounds at every number of bases -/

open scoped Pointwise

open Finset Filter Topology Green53BasisHoles Green53ExactMedianCaps
namespace Green53MedianAffineBlocking
open scoped Classical

theorem dimension_window {K d s : ℕ} (rate : loss_rate K d<1) (few : K<2^s-1) :
    Tendsto (fun n => fail_share K n (fun b => n%2=0 → ∀ (c : Fin K → Cube n) (T : Finset (Cube n)),
      2*T.card<2^(n/4) → n-s≤double_dimension b c T ∧ double_dimension b c T≤n-(d+1))) atTop (𝓝 0) := by
  apply transfer_limit (d:=d) _ rate
  filter_upwards [eventually_ge_atTop s,eventually_ge_atTop d,eventually_ge_atTop ((2^s-1)*s)]
    with n sn dn size b good even c T small
  exact ⟨sparse_dimension even sn (sparse_threshold few sn size) good.1 c T small,
    even_blocked_dimension even dn good.2 c T⟩

theorem dyadic_window {K d s : ℕ} (many : 2^d*(d+1)≤K) (few : K<2^s-1) :
    Tendsto (fun n => fail_share K n (fun b => n%2=0 → ∀ (c : Fin K → Cube n) (T : Finset (Cube n)),
      2*T.card<2^(n/4) → n-s≤double_dimension b c T ∧ double_dimension b c T≤n-(d+1))) atTop (𝓝 0) :=
  dimension_window ((scale_rate many).trans_lt (by norm_num)) few

theorem logarithmic_window {j K : ℕ} (large : 4≤j) (lo : 2^j≤K) (hi : K<2^(j+1)) :
    let d := j-(Nat.log2 (j+1)+1)
    Tendsto (fun n => fail_share K n (fun b => n%2=0 → ∀ (c : Fin K → Cube n) (T : Finset (Cube n)),
      2*T.card<2^(n/4) → n-(j+2)≤double_dimension b c T ∧ double_dimension b c T≤n-(d+1))) atTop (𝓝 0) := by
  let h := Nat.log2 (j+1)+1
  have gap : j+1<2^h := Nat.lt_log2_self
  have aux : ∀ z : ℕ,4≤z → z+1≤2^(z-1) := by
    intro z hz
    induction z,hz using Nat.le_induction with
    | base => decide
    | succ z hz ih =>
      rw [show z+1-1=(z-1)+1 by omega,pow_succ]
      omega
  have jle := aux j large
  have le : h≤j := by
    dsimp [h]
    have exp : 2^(Nat.log2 (j+1))≤j+1 := Nat.log2_self_le (by omega)
    have cmp := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (exp.trans jle)
    omega
  dsimp only
  apply dyadic_window
  · calc
      2^(j-h)*(j-h+1) ≤ 2^(j-h)*2^h := Nat.mul_le_mul_left _ (by omega)
      _ = 2^j := by rw [←pow_add,Nat.sub_add_cancel le]
      _ ≤ K := lo
  · have pos := Nat.two_pow_pos (j+1)
    rw [show j+2=(j+1)+1 by omega,pow_succ]
    omega

end Green53MedianAffineBlocking

#print axioms Green53MedianAffineBlocking.dimension_window
#print axioms Green53MedianAffineBlocking.dyadic_window
#print axioms Green53MedianAffineBlocking.logarithmic_window
