import HosoyaSplitStephensUpper

/-! A finite rational enclosure for the unrestricted Lucas–Fibonacci
divisor constant, including a telescoping bound for the infinite tail. -/
namespace Arxiv.«2211.10788».FormIndexSupport
open Finset Filter Topology HosoyaSplitDensity OddHosoyaAction
open scoped Classical
noncomputable section

def stephensStep (k : ℕ) : ℝ := if k.Prime then 1-fullMass k else 1
def stephensPrefix (m : ℕ) : ℝ := ∏ k∈range (m+1),stephensStep k

theorem prefix_limit : Tendsto stephensPrefix atTop (𝓝 stephens) := by
  let s := fun m : ℕ => m.primesLE.subtype Nat.Prime
  have mem (p : Nat.Primes) (m : ℕ) : p∈s m ↔ p.val ≤ m := by
    rcases p with ⟨q,pr⟩
    change (⟨q,pr⟩ : Subtype Nat.Prime) ∈ m.primesLE.subtype Nat.Prime ↔ q ≤ m
    rw [mem_subtype,Nat.mem_primesLE]
    exact and_iff_left pr
  have cofinal : Tendsto s atTop atTop := tendsto_atTop_finset_of_monotone
    (fun _ _ h p hp => (mem p _).mpr (((mem p _).mp hp).trans h))
    (fun p => ⟨p.val,(mem p _).mpr le_rfl⟩)
  apply (stephens_converges.comp cofinal).congr
  intro m
  change (∏ q∈m.primesLE.subtype Nat.Prime,(1-fullMass q.val))=_
  rw [prod_subtype_eq_prod_filter (fun n : ℕ => 1-fullMass n),Nat.primesLE_eq_filter_range]
  simp only [filter_filter,and_self]
  rw [prod_filter]
  rfl

theorem step_estimate {k : ℕ} (hk : 2 ≤ k) :
    0 ≤ 1-stephensStep k ∧ 1-stephensStep k ≤ 1/((k:ℝ)-1)-1/(k:ℝ) := by
  let x : ℝ := k
  have hx : 2 ≤ x := by dsimp [x];exact_mod_cast hk
  have h₁ : 0 < x-1 := by linarith
  have h₃ : 0 < x^3-1 := by nlinarith [show 1 < x^3 from one_lt_pow₀ (by linarith : 1 < x) (by decide)]
  have diff : 1/(x-1)-1/x=1/((x-1)*x) := by field_simp;ring
  unfold stephensStep
  split_ifs with pr
  · rw [sub_sub_cancel]
    change 0 ≤ x/(x^3-1) ∧ x/(x^3-1) ≤ 1/(x-1)-1/x
    rw [diff]
    refine ⟨div_nonneg (by linarith) h₃.le,(div_le_div_iff₀ h₃ (mul_pos h₁ (by linarith))).mpr ?_⟩
    nlinarith [sq_nonneg (x-2)]
  · change 0 ≤ 1-(1:ℝ) ∧ 1-1 ≤ 1/(x-1)-1/x
    rw [sub_self,diff]
    exact ⟨le_rfl,by positivity⟩

theorem prefix_bounds (m : ℕ) : 0 ≤ stephensPrefix m ∧ stephensPrefix m ≤ 1 := by
  have bounds (q : ℕ) : 0 ≤ stephensStep q ∧ stephensStep q ≤ 1 := by
    by_cases pr : q.Prime
    · have h := step_estimate pr.two_le
      have two : (2:ℝ) ≤ q := by exact_mod_cast pr.two_le
      have inv : 1/((q:ℝ)-1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      constructor <;> linarith [show (0:ℝ) ≤ 1/q by positivity]
    · simp [stephensStep,pr]
  exact ⟨prod_nonneg (fun k _ => (bounds k).1),prod_le_one (fun k _ => (bounds k).1) (fun k _ => (bounds k).2)⟩

theorem prefix_error {m : ℕ} (hm : 137 ≤ m) :
    stephensPrefix 137-1/137+1/(m:ℝ) ≤ stephensPrefix m ∧ stephensPrefix m ≤ stephensPrefix 137 := by
  induction m,hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have b := step_estimate (k:=m+1) (by omega)
    have pos := prefix_bounds m
    have cost := mul_le_mul_of_nonneg_right pos.2 b.1
    have hi := mul_nonneg pos.1 b.1
    rw [one_mul] at cost
    have step : stephensPrefix (m+1)=stephensPrefix m*stephensStep (m+1) := prod_range_succ ..
    rw [step]
    push_cast at b ⊢
    rw [add_sub_cancel_right] at b
    constructor <;> linarith only [ih.1,ih.2,b.2,cost,hi]

def rationalStep (k : ℕ) : ℚ := if k.Prime then 1-(k:ℚ)/((k:ℚ)^3-1) else 1
def rationalPrefix (m : ℕ) : ℚ := ∏ k∈range (m+1),rationalStep k

theorem rational_prefix (m : ℕ) : (rationalPrefix m : ℝ)=stephensPrefix m := by
  simp only [rationalPrefix,stephensPrefix,Rat.cast_prod]
  apply prod_congr rfl
  intro k _
  by_cases pr : k.Prime <;> simp [rationalStep,stephensStep,fullMass,pr]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem corrected_stephens_bounds :
    (57/100:ℝ) < (1573727/1569610:ℝ)*stephens ∧
      (1573727/1569610:ℝ)*stephens < 58/100 := by
  have check : (57/100:ℚ) < (1573727/1569610:ℚ)*(rationalPrefix 137-1/137) ∧
      (1573727/1569610:ℚ)*rationalPrefix 137 < 58/100 := by decide +kernel
  have lo : (57/100:ℝ) < (1573727/1569610:ℝ)*(stephensPrefix 137-1/137) := by
    rw [←rational_prefix]
    have v : ((57/100:ℚ):ℝ)<(((1573727/1569610:ℚ)*(rationalPrefix 137-1/137):ℚ):ℝ) := Rat.cast_lt.mpr check.1
    push_cast at v
    exact v
  have hi : (1573727/1569610:ℝ)*stephensPrefix 137 < 58/100 := by
    rw [←rational_prefix]
    have v : (((1573727/1569610:ℚ)*rationalPrefix 137:ℚ):ℝ)<((58/100:ℚ):ℝ) := Rat.cast_lt.mpr check.2
    push_cast at v
    exact v
  have sup := le_of_tendsto prefix_limit ((eventually_ge_atTop 137).mono fun m hm => (prefix_error hm).2)
  have inf : stephensPrefix 137-1/137 ≤ stephens := ge_of_tendsto prefix_limit (by
    filter_upwards [eventually_ge_atTop 137] with m hm
    linarith [(prefix_error hm).1,show 0 ≤ 1/(m:ℝ) by positivity])
  constructor <;> linarith only [lo,hi,sup,inf]

#print axioms prefix_limit
#print axioms corrected_stephens_bounds
end
end Arxiv.«2211.10788».FormIndexSupport
