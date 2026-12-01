import Erdos478CyclotomicSliceAbundance

/-! The first floor(sqrt n) slots cost at most 2n endpoints. Their loss
inside x(log x+c) is absorbed by any fixed additive slack in the logarithm. -/
namespace Erdos478.PeriodWitness
open Real Filter
open scoped Topology

theorem sqrt_loss (n : ℕ) : Nat.sqrt n*(Nat.sqrt n+1)≤2*n := by
  rw [Nat.mul_add,Nat.mul_one]
  have := Nat.sqrt_le n
  have := Nat.sqrt_le_self n
  omega

theorem retained_large {n : ℕ} (hn : 2≤n) :
    n*n≤2*tailMass n (Nat.sqrt n) ∧ n≤tailMass n (Nat.sqrt n) := by
  have loss := sqrt_loss n
  have prod : 2*n≤n*n := by simpa [mul_comm] using Nat.mul_le_mul_left n hn
  have tot : n*(n+1)=n*n+n := by ring
  unfold tailMass
  omega

theorem absorb_removed_mass (c : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, let Q := (n:ℝ)*(n+1)
      let M := (tailMass n (Nat.sqrt n):ℝ)
      Q*(log Q+c)≤M*(log M+c+ε) := by
  have small : Tendsto (fun n : ℕ ↦ log (n:ℝ)/(n:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  have divsmall := small.eventually_lt_const (by positivity : (0:ℝ)<ε/16)
  filter_upwards [eventually_ge_atTop 2,divsmall,tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (8*(log 2+|c|+1)/ε)] with n hn hlog hbig
  let Q := (n:ℝ)*(n+1)
  let M : ℝ := tailMass n (Nat.sqrt n)
  let R : ℝ := Nat.sqrt n*(Nat.sqrt n+1)
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have nn : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have loss : R≤2*n := by dsimp [R];exact_mod_cast sqrt_loss n
  obtain ⟨md,mn⟩ := retained_large hn
  have mp : 0<M := np.trans_le (by dsimp [M];exact_mod_cast mn)
  have md' : (n:ℝ)*n≤2*M := by dsimp [M];exact_mod_cast md
  have mr : M+R=Q := by
    have le : Nat.sqrt n*(Nat.sqrt n+1)≤n*(n+1) :=
      Nat.mul_le_mul (Nat.sqrt_le_self _) (Nat.add_le_add_right (Nat.sqrt_le_self _) 1)
    dsimp only [M,Q,R]
    exact_mod_cast (Nat.sub_add_cancel le : tailMass n (Nat.sqrt n)+Nat.sqrt n*(Nat.sqrt n+1)=n*(n+1))
  have qp : 0<Q := by dsimp [Q];positivity
  have qlarge : 1≤Q := by dsimp [Q];nlinarith [sq_nonneg (n:ℝ)]
  have logQ : log Q≤2*log n+log 2 := by
    rw [show Q=(n:ℝ)*(n+1) from rfl,log_mul np.ne' (by positivity)]
    have up := log_le_log (by positivity : 0<(n:ℝ)+1) (show (n:ℝ)+1≤2*n by linarith)
    rw [log_mul (by norm_num : (2:ℝ)≠0) np.ne'] at up
    linarith
  have slope : 4*(log Q+|c|+1)≤ε*n := by
    have lo := (div_lt_iff₀ np).mp hlog
    have hi := (div_le_iff₀ he).mp hbig
    linarith only [logQ,lo,hi]
  have sec := log_le_sub_one_of_pos (div_pos qp mp)
  rw [log_div qp.ne' mp.ne'] at sec
  have sec' := mul_le_mul_of_nonneg_right sec mp.le
  rw [sub_mul (Q/M) 1 M,div_mul_cancel₀ _ mp.ne',one_mul] at sec'
  have rpos : 0≤R := by dsimp [R];positivity
  have plus : 0≤log Q+|c|+1 := by linarith [log_nonneg qlarge,abs_nonneg c]
  have remove := mul_le_mul_of_nonneg_right loss plus
  have budget := mul_le_mul_of_nonneg_right slope np.le
  have cover := mul_le_mul_of_nonneg_right md' he.le
  have ac := mul_le_mul_of_nonneg_left (le_abs_self c) rpos
  change Q*(log Q+c)≤M*(log M+c+ε)
  calc Q*(log Q+c) = M*(log M+c)+((log Q-log M)*M+R*(log Q+c)) := by rw [←mr];ring
       _ ≤ M*(log M+c)+R*(log Q+|c|+1) := by linarith only [sec',mr,ac]
       _ ≤ M*(log M+c+ε) := by nlinarith only [remove,budget,cover]

#print axioms sqrt_loss
#print axioms retained_large
#print axioms absorb_removed_mass
end Erdos478.PeriodWitness
