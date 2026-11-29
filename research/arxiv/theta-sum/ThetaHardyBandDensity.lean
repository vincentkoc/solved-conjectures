import ThetaHardyBandDiagonal

/-! An explicit count and relative-density bound for the exceptional primes of a growing band. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyBandDensity
open ThetaPrimeDensity

def budget (n : ℕ) := √(log (n:ℝ))

theorem monotone : Monotone budget := by
  intro m n le
  by_cases pos : m=0
  · simp [pos,budget,sqrt_nonneg]
  exact sqrt_le_sqrt (log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero pos)) (by exact_mod_cast le))

theorem grows : Tendsto budget atTop atTop :=
  tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))

theorem count {E : ℕ → Prop} (h : ∀ X : ℕ,2≤X → ((primeSet E X).card:ℝ)≤budget X*X/(log X)^2)
    (X : ℕ) (x : 2≤X) : ((primeSet E X).card:ℝ)≤X/(log X*√(log X)) := by
  have lp := log_pos (show (1:ℝ)<X by exact_mod_cast x)
  have rt := sqrt_pos.mpr lp
  apply (h X x).trans_eq
  unfold budget
  field_simp [rt.ne',lp.ne']
  nlinarith only [mul_self_sqrt lp.le]

theorem density {E : ℕ → Prop} (h : ∀ X : ℕ,2≤X → ((primeSet E X).card:ℝ)≤X/(log X*√(log X))) :
    Tendsto (fun X : ℕ => ((primeSet E X).card:ℝ)/Nat.primeCounting X) atTop (𝓝 0) := by
  have ht := (tendsto_const_nhds (x:=2/log 2)).div_atTop grows
  apply squeeze_zero' (Eventually.of_forall fun X => by positivity) _ ht
  filter_upwards [prime_count_lower,eventually_ge_atTop 2] with X pi x
  have xx : (1:ℝ)<X := by exact_mod_cast x
  have lp := log_pos xx
  have ln := log_pos (by norm_num : (1:ℝ)<2)
  have pp : 0<(Nat.primeCounting X:ℝ) := by nlinarith only [pi,mul_pos ln (zero_lt_one.trans xx),lp]
  have root := sqrt_pos.mpr lp
  have b := (le_div_iff₀ (mul_pos lp root)).mp (h X x)
  change _≤2/log 2/√(log X)
  rw [div_div,div_le_div_iff₀ pp (mul_pos ln root)]
  apply le_of_mul_le_mul_right (a:=log X) _ lp
  nlinarith only [mul_le_mul_of_nonneg_right pi (show (0:ℝ)≤2 by norm_num),mul_le_mul_of_nonneg_right b ln.le]

end Arxiv.«2501.03234».ThetaHardyBandDensity
#print axioms Arxiv.«2501.03234».ThetaHardyBandDensity.count
#print axioms Arxiv.«2501.03234».ThetaHardyBandDensity.density
