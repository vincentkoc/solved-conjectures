import Green45AlmostPrimeGrowth

/-! # The cost on dilates of the almost-prime witnesses -/

namespace Green45MovedWeightedCost

open Finset Real Filter Green45AlmostPrimeRecurrence Green45AlmostPrimeGrowth Green45MovedResidueDebt
open scoped Topology

theorem scaled_lower {D : ℕ} (dp : 0 < D) (r : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      c*N*(log (log N))^r ≤ (witnesses (r+1) (N/D)).card*log N := by
  obtain ⟨v,vp,event⟩ := witnesses_grow r
  have dt : Tendsto (fun N : ℕ => N/D) atTop atTop := by
    refine tendsto_atTop.mpr fun M => ?_
    filter_upwards [eventually_ge_atTop (M*D)] with n hn
    exact (Nat.le_div_iff_mul_le dp).mpr hn
  have grow := (tendsto_log_atTop.comp (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))).comp dt
  let C : ℝ := 2*D*2^r
  have cp : 0 < C := by dsimp [C]; positivity
  refine ⟨v/C,div_pos vp cp,?_⟩
  filter_upwards [dt.eventually event,dt.eventually_ge_atTop (2*D),grow.eventually_ge_atTop (log 2)]
    with N he size ll
  let X := N/D
  change v*X*log (log X)^r ≤ (witnesses (r+1) X).card*log X at he
  change 2*D ≤ X at size
  change log 2 ≤ log (log X) at ll
  have xp : 1 < X := by omega
  have xn : X ≤ N := Nat.div_le_self ..
  have np : 1 < N := xp.trans_le xn
  have rem := Nat.mod_lt N dp
  have division :=  Nat.mod_add_div N D
  have dom : N ≤ 2*D*X := by
    change N ≤ 2*D*(N/D)
    have le : D ≤ D*(N/D) := by simpa using Nat.mul_le_mul_left D (show 1 ≤ N/D from xp.le)
    nlinarith only [rem,division,le]
  have square : N ≤ X^2 := dom.trans (by simpa [pow_two] using Nat.mul_le_mul_right X size)
  have xr : (1:ℝ) < X := by exact_mod_cast xp
  have nr : (1:ℝ) < N := by exact_mod_cast np
  have logs := log_le_log (by linarith : (0:ℝ)<N) (by exact_mod_cast square : (N:ℝ) ≤ X^2)
  rw [log_pow] at logs
  have it := log_le_log (log_pos nr) logs
  norm_num only [Nat.cast_ofNat] at it
  rw [log_mul (by norm_num : (2:ℝ) ≠ 0) (log_pos xr).ne'] at it
  have ln := log_le_log (by linarith : (0:ℝ)<X) (by exact_mod_cast xn : (X:ℝ)≤N)
  have big := ll.trans (log_le_log (log_pos xr) ln)
  have pos : 0 ≤ log (log N) := (log_nonneg (by norm_num : (1:ℝ) ≤ 2)).trans big
  have pw := pow_le_pow_left₀ pos (show log (log N) ≤ 2*log (log X) by linarith) r
  rw [mul_pow] at pw
  have nle : (N:ℝ) ≤ 2*D*X := by exact_mod_cast dom
  have product := mul_le_mul nle pw (pow_nonneg pos _) (by positivity : (0:ℝ)≤2*D*X)
  have rhs := mul_le_mul_of_nonneg_left ln (Nat.cast_nonneg (α:=ℝ) (witnesses (r+1) X).card)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ cp]
  calc
    _ = v*(N*log (log N)^r) := by ring
    _ ≤ v*((2*D*X)*((2:ℝ)^r*log (log X)^r)) := mul_le_mul_of_nonneg_left product vp.le
    _ = (v*X*log (log X)^r)*C := by dsimp [C]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (he.trans rhs) cp.le

/-- Necessary switched-prime capacity for every cover of multiplicity r+2,
on every fixed dilation avoiding its prime divisors' chosen classes. -/
theorem weighted_cost {D : ℕ} (dp : 0 < D) (r : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ a : ℕ → ℕ, Covers (r+2) N a →
      (∀ p ∈ D.primeFactors, ¬ a p ≡ 0 [MOD p]) →
      c*N*log (log N)^r ≤ (∑ p ∈ moved N D a, ((((N/D)/p:ℕ):ℝ)+1))*log N := by
  obtain ⟨c,cp,ev⟩ := scaled_lower dp r
  refine ⟨c,cp,?_⟩
  filter_upwards [ev,eventually_ge_atTop 1] with N hn np a cover avoid
  have finite := witnesses_le_capacity (X:=N/D) (h:=r+1) cover avoid dp (Nat.mul_div_le N D)
  have le : ((witnesses (r+1) (N/D)).card:ℝ) ≤ ∑ p ∈ moved N D a, ((((N/D)/p:ℕ):ℝ)+1) := by exact_mod_cast finite
  exact hn.trans (mul_le_mul_of_nonneg_right le (log_nonneg (by exact_mod_cast np)))

end Green45MovedWeightedCost

#print axioms Green45MovedWeightedCost.scaled_lower
#print axioms Green45MovedWeightedCost.weighted_cost
