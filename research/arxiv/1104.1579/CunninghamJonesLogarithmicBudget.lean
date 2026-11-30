import CunninghamJonesLogarithmicDegrees

/-! Logarithmic factors and the moving degree budget at a fixed parameter height. -/
namespace CunninghamChain.JonesFactorCounting
open Filter
open scoped Topology

theorem log_two_tendsto : Tendsto (Nat.log 2) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop (2^k),eventually_ge_atTop (1:ℕ)] with n nk hn
  exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr nk

theorem log_payment (C k : ℕ) : ∀ᶠ n : ℕ in atTop, C*(Nat.log 2 n+1)^k≤n := by
  have small : Tendsto (fun m : ℕ => ((C:ℝ)*2^k)*((m:ℝ)^k/2^m)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ)<2)).const_mul
      ((C:ℝ)*2^k)
  have ev := small.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [log_two_tendsto.eventually ev,log_two_tendsto.eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℕ)] with n pay pos np
  let m := Nat.log 2 n
  change ((C:ℝ)*2^k)*((m:ℝ)^k/2^m)<1 at pay
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at pay
  have xn : C*2^k*m^k≤2^m := by exact_mod_cast pay.le
  have cmp : m+1≤2*m := by dsimp [m];omega
  calc C*(m+1)^k ≤ C*(2*m)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cmp _)
       _ = C*2^k*m^k := by rw [mul_pow,Nat.mul_assoc]
       _ ≤ 2^m := xn
       _ ≤ n := Nat.pow_log_le_self 2 (by omega)

theorem subpower_window (n : ℕ) :
    ∀ᶠ T : ℕ in atTop, ∀ J : ℕ, 2*n*J≤Nat.log 2 T → (failures J T).card^n≤T := by
  rcases eq_or_ne n 0 with rfl|np
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with T h
    simp [h]
  filter_upwards [log_payment (1152^(2*n)) (3*(2*n)),eventually_ge_atTop (1:ℕ)] with T pay tp
  let L := Nat.log 2 T+1
  change 1152^(2*n)*L^(3*(2*n))≤T at pay
  intro J room
  have jl : J≤Nat.log 2 T :=
    (Nat.le_mul_of_pos_left J (by omega : 0<2*n)).trans room
  have size : J+2≤2*L := by dsimp [L];omega
  have cost : 288*L*(J+2)^2≤1152*L^3 := by
    have h := Nat.mul_le_mul_left (288*L) (Nat.pow_le_pow_left size 2)
    nlinarith only [h]
  have captured : (288*L*(J+2)^2)^(2*n)≤T := by
    apply (Nat.pow_le_pow_left cost _).trans
    simpa only [mul_pow,← pow_mul] using pay
  have dyadic : (2^J)^(2*n)≤T := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (by simpa [Nat.mul_comm] using room)).trans
      (Nat.pow_log_le_self 2 (by omega))
  have b := Nat.pow_le_pow_left (logarithmic_degree_count J T) (2*n)
  rw [mul_pow] at b
  have finish := b.trans (Nat.mul_le_mul captured dyadic)
  rw [show 2*n=n*2 by omega,pow_mul,← sq] at finish
  exact (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp finish

theorem near_logarithmic_window {J T : ℕ} (tp : 0<T)
    (budget : J+4*(Nat.log 2 (Nat.log 2 T+2)+1)≤Nat.log 2 T) :
    (Nat.log 2 T+2)*(failures J T).card≤288*T := by
  let L := Nat.log 2 T
  let D := Nat.log 2 (L+2)+1
  have low : L+2≤2^D := (Nat.lt_pow_succ_log_self (by decide) _).le
  have fit : (L+2)^4*2^J≤T := by
    apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left low 4)).trans
    rw [← pow_mul,← pow_add]
    exact (Nat.pow_le_pow_right (by decide) (by change J+4*D≤L at budget;simpa [Nat.mul_comm,Nat.add_comm] using budget)).trans
      (Nat.pow_log_le_self 2 (by omega))
  have jle : J+2≤L+2 := by change J+4*D≤L at budget;omega
  have count := Nat.mul_le_mul_left (L+2) (logarithmic_degree_count J T)
  change (L+2)*(failures J T).card≤(L+2)*(288*(L+1)*(J+2)^2*2^J) at count
  calc (L+2)*(failures J T).card ≤ _ := count
       _ ≤ (L+2)*(288*(L+2)*(L+2)^2*2^J) := by gcongr; omega
       _ = 288*((L+2)^4*2^J) := by ring
       _ ≤ _ := Nat.mul_le_mul_left _ fit

def frontier (T : ℕ) := Nat.log 2 T-4*(Nat.log 2 (Nat.log 2 T+2)+1)

theorem frontier_bound :
    ∀ᶠ T : ℕ in atTop, (Nat.log 2 T+2)*(failures (frontier T) T).card≤288*T := by
  have grow : Tendsto (fun T : ℕ => Nat.log 2 T+2) atTop atTop :=
    tendsto_atTop_mono (fun T => Nat.le_add_right (Nat.log 2 T) 2) log_two_tendsto
  filter_upwards [grow.eventually (log_payment 8 1),log_two_tendsto.eventually_ge_atTop 2,
    eventually_ge_atTop (1:ℕ)] with T fee big tp
  apply near_logarithmic_window tp
  unfold frontier
  simp only [pow_one] at fee
  omega

#print axioms frontier_bound
#print axioms subpower_window
#print axioms near_logarithmic_window
end CunninghamChain.JonesFactorCounting
