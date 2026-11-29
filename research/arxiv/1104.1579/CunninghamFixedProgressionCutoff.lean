import CunninghamFixedProgressionSieve

/-! Every sufficiently large cutoff fits between consecutive quadratic
sieve levels. This keeps the same power-saving roughness at all cutoffs. -/
namespace CunninghamChain.PrimeModulusSieve
open Filter Real BrunBlocks
open scoped Topology
noncomputable section

theorem cutoff_levels {H A W : ℕ} (hH : 1 < H) (hA : 2 ≤ A) :
    ∀ᶠ x : ℕ in atTop, ∃ J : ℕ,
      W ≤ level H J ∧ (level H J)^A ≤ x ∧ x < (level H J)^(2*A) ∧
      (J : ℝ)+1 ≤ log x := by
  classical
  filter_upwards [eventually_ge_atTop ((level H W)^A), eventually_ge_atTop W] with x hx wx
  let P (j : ℕ) := (level H j)^A ≤ x
  let J := Nat.findGreatest P x
  have le : (level H J)^A ≤ x := Nat.findGreatest_spec (P:=P) wx hx
  have wj : W ≤ J := Nat.le_findGreatest (P:=P) wx hx
  have grow (j : ℕ) : j < level H j := (Nat.lt_two_pow_self (n:=j)).trans_le
    ((Nat.lt_two_pow_self (n:=2^j)).le.trans (Nat.pow_le_pow_left hH _))
  have next : ¬P (J+1) := by
    by_cases lo : J+1 ≤ x
    · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) lo
    · intro yes
      exact lo (((grow (J+1)).le.trans (Nat.le_self_pow (by omega) _)).trans yes)
  have sq : level H (J+1) = (level H J)^2 := by simp [level,Nat.pow_succ,←pow_mul]
  have upper : x < (level H J)^(2*A) := by
    change ¬ (level H (J+1))^A ≤ x at next
    rwa [sq,←pow_mul,not_le] at next
  have hp : 0 < level H J := by dsimp [level];positivity
  have lower : log (((level H J)^A:ℕ):ℝ) ≤ log x :=
    log_le_log (by exact_mod_cast pow_pos hp A) (by exact_mod_cast le)
  have identity : log (((level H J)^A:ℕ):ℝ) = A*((2:ℝ)^J * log H) := by
    simp only [level,Nat.cast_pow,log_pow,Nat.cast_ofNat]
  have logH := log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast hH : (2:ℝ)≤H)
  have a2 : (2:ℝ) ≤ A := by exact_mod_cast hA
  have prod : 1 ≤ (A:ℝ)*log H := by
    have h : (1/2:ℝ) ≤ log H := by linarith [log_two_gt_d9]
    nlinarith only [mul_le_mul a2 h (by norm_num : (0:ℝ)≤1/2) (by positivity : (0:ℝ)≤A)]
  refine ⟨J,wj.trans (grow J).le,le,upper,?_⟩
  calc
    _ ≤ (2:ℝ)^J := by exact_mod_cast (Nat.lt_two_pow_self (n:=J))
    _ ≤ (A:ℝ)*((2:ℝ)^J*log H) := by
      simpa only [one_mul,mul_one,mul_comm,mul_left_comm,mul_assoc] using
        mul_le_mul_of_nonneg_left prod (by positivity : 0 ≤ (2:ℝ)^J)
    _ ≤ log x := identity ▸ lower

#print axioms cutoff_levels
end
end CunninghamChain.PrimeModulusSieve
