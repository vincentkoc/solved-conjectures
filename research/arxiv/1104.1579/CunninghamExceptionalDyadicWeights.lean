import CunninghamIntrinsicSeedScale
import CunninghamExceptionalReciprocalBounds

/-! Reciprocal weights on dyadic blocks of prime seeds that fail the
concentration test at their own height and scale. -/
namespace CunninghamChain.OrbitConcentration
open Finset Filter Real Topology PrivateFactors PrimeSeedSieve
open scoped Classical
noncomputable section

def exceptionalWeight (A : ℕ) (s : ℝ) (p : ℕ) : ℝ :=
  if exceptionalSeed A s p then (p:ℝ)⁻¹ else 0

theorem exceptionalWeight_nonneg (A p : ℕ) (s : ℝ) : 0≤exceptionalWeight A s p := by
  unfold exceptionalWeight
  split <;> positivity

theorem block_count (A : ℕ) {s t : ℝ} (tp : 0<t) (st : t<s) :
    ∀ᶠ n : ℕ in atTop,let x := 2^(n+1)
      (∑ p∈Ico (2^n) x,exceptionalWeight A s p) ≤
      ((outliers x (intrinsicHeight A x) ((loglogN x)^t)).card:ℝ)/(2:ℝ)^n := by
  have top : Tendsto (fun n : ℕ => (2:ℕ)^(n+1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(2:ℕ))).comp (tendsto_add_atTop_nat 1)
  filter_upwards [top.eventually (intrinsic_block A tp st),eventually_ge_atTop 1] with n test hn
  let x : ℕ := 2^(n+1)
  let S := (Ico (2^n) x).filter (exceptionalSeed A s)
  have sub : S⊆outliers x (intrinsicHeight A x) ((loglogN x)^t) := by
    intro p h
    obtain ⟨mem,bad⟩ := mem_filter.mp h
    obtain ⟨lo,hi⟩ := mem_Ico.mp mem
    apply test p hi.le _ bad
    calc
      _ ≤ 2^(n*2) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2^n)^2 := pow_mul ..
      _ ≤ _ := Nat.pow_le_pow_left lo 2
  calc
    _ = ∑ p∈S,(p:ℝ)⁻¹ := by simp [S,exceptionalWeight,sum_filter,x]
    _ ≤ ∑ _p∈S,((2:ℝ)^n)⁻¹ := sum_le_sum fun p h => inv_anti₀ (by positivity)
      (by exact_mod_cast (mem_Ico.mp (mem_filter.mp h).1).1)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card sub) (by positivity)

theorem dyadic_logs : ∀ᶠ n : ℕ in atTop, let x : ℕ := 2^(n+1)
    0<log (n:ℝ) ∧ (n:ℝ)*log 2 ≤ log x ∧ log n/2 ≤ loglogN x := by
  have logtop := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [logtop.eventually_ge_atTop (-2*log (log 2)),eventually_ge_atTop 2] with n big ht
  have nn : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have eq : log (((2:ℕ)^(n+1):ℕ):ℝ)=((n:ℝ)+1)*log 2 := by
    push_cast
    rw [log_pow]
    push_cast
    rfl
  change 0<log (n:ℝ) ∧ _ ∧ log n/2≤ log (log _)
  rw [eq,log_mul (by positivity) (log_pos (by norm_num)).ne']
  have lg := log_le_log (by linarith : (0:ℝ)<n) (by linarith : (n:ℝ)≤n+1)
  change -2*log (log 2)≤ log (n:ℝ) at big
  exact ⟨log_pos nn,by linarith [log_pos (by norm_num : (1:ℝ)<2)],by linarith⟩

#print axioms block_count
#print axioms dyadic_logs
end
end CunninghamChain.OrbitConcentration
