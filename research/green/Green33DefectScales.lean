import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Uniform scales for variable error budgets
-/

/-! Uniform integer scales for the absolute count. -/
open Filter
namespace Green33AbsoluteCounting

private theorem sample_decay (θ : ℝ) (tp : 0≤θ) (tu : θ≤1) (t k : ℕ)
    (big : 24*k≤((t:ℝ)*θ)^4) : (1-θ)^t*k≤1 := by
  have exp := Real.pow_div_factorial_le_exp ((t:ℝ)*θ) (by positivity) 4
  norm_num at exp
  have strength : (k:ℝ)≤Real.exp ((t:ℝ)*θ) := by linarith
  have base := pow_le_pow_left₀ (sub_nonneg.mpr tu) (Real.one_sub_le_exp_neg θ) t
  rw [←Real.exp_nat_mul] at base
  rw [mul_neg,Real.exp_neg] at base
  calc
    _ ≤ (Real.exp ((t:ℝ)*θ))⁻¹*(k:ℝ) := mul_le_mul_of_nonneg_right base (Nat.cast_nonneg _)
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left strength (inv_nonneg.mpr (Real.exp_pos ((t:ℝ)*θ)).le)

/-- A common sample size works throughout the prefix recursion. -/
theorem scale_sample {u s k B : ℕ} (up : 100000≤u) (bp : 0<B) (large : B*u^15≤s)
    (sk : s≤k) (top : k≤B*u^16) :
    (1-(s:ℝ)^2/(8*(k:ℝ)^2))^(u^8)*k≤B := by
  have uj : (0:ℝ)<u := by exact_mod_cast (show 0<u by omega)
  have sj : 0<s := (Nat.mul_pos bp (Nat.pow_pos (show 0<u by omega))).trans_le large
  have kj : (0:ℝ)<k := by exact_mod_cast sj.trans_le sk
  have L : (B:ℝ)*(u:ℝ)^15≤s := by exact_mod_cast large
  have K : (k:ℝ)≤(B:ℝ)*(u:ℝ)^16 := by exact_mod_cast top
  let θ := (s:ℝ)^2/(8*(k:ℝ)^2)
  have θ0 : 0≤θ := by dsimp [θ]; positivity
  have θ1 : θ≤1 := by
    apply (div_le_one (by positivity : 0<8*(k:ℝ)^2)).mpr
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg s (α:=ℝ)) (show (s:ℝ)≤k by exact_mod_cast sk) 2]
  have θlow : 1/(8*(u:ℝ)^2)≤θ := by
    apply (div_le_div_iff₀ (by positivity) (by positivity : 0<8*(k:ℝ)^2)).mpr
    have uL := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) L 2) (sq_nonneg (u:ℝ))
    nlinarith only [uL,pow_le_pow_left₀ kj.le K 2]
  have lower : (u:ℝ)^6/8≤((u^8:ℕ):ℝ)*θ := by
    rw [Nat.cast_pow]
    calc
      _ = (u:ℝ)^8*(1/(8*(u:ℝ)^2)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left θlow (by positivity)
  have decay : (1-θ)^(u^8)*((u^16:ℕ):ℝ)≤1 := by
    apply sample_decay θ θ0 θ1
    have hu8 : (98304:ℝ)≤(u:ℝ)^8 := by
      exact_mod_cast (show 98304≤u^8 from (by omega : 98304≤u).trans (Nat.le_self_pow (by decide) u))
    rw [Nat.cast_pow]
    nlinarith only [mul_le_mul_of_nonneg_left hu8 (show 0≤(u:ℝ)^16 by positivity),pow_le_pow_left₀ (by positivity) lower 4]
  calc
    _ ≤ (1-θ)^(u^8)*((B:ℝ)*(u:ℝ)^16) := mul_le_mul_of_nonneg_left K (pow_nonneg (sub_nonneg.mpr θ1) _)
    _ = (B:ℝ)*((1-θ)^(u^8)*((u^16:ℕ):ℝ)) := by push_cast;ring
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left decay (Nat.cast_nonneg B (α:=ℝ))

private theorem root_exists (k B : ℕ) (bp : 0<B) : ∃ u : ℕ,k≤B*u^16 :=
  ⟨k,(Nat.le_self_pow (by decide) k).trans (Nat.le_mul_of_pos_left _ bp)⟩

noncomputable def rootScale (k B : ℕ) (bp : 0<B) := Nat.find (root_exists k B bp)

theorem scale_upper (k B : ℕ) (bp : 0<B) : k ≤ B*(rootScale k B bp)^16 := Nat.find_spec (root_exists k B bp)

/-- The dyadic comparison loses only an absolute factor once the relative
root is at least two. -/
theorem scale_lower (k B : ℕ) (bp : 0<B) (large : 2≤rootScale k B bp) :
    B*(rootScale k B bp)^16 ≤ 65536*k ∧ B≤k := by
  let u := rootScale k B bp
  change 2≤u at large
  have prev : ¬ k≤B*(u-1)^16 := Nat.find_min (root_exists k B bp) (show u-1<u by omega)
  have cmp : u≤2*(u-1) := by omega
  constructor
  · calc
      _ ≤ B*(2*(u-1))^16 := Nat.mul_le_mul_left B (Nat.pow_le_pow_left cmp 16)
      _ = 65536*(B*(u-1)^16) := by rw [mul_pow];ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  · exact (Nat.le_mul_of_pos_right _ (Nat.pow_pos (n:=16) (show 0<u-1 by omega))).trans (by omega)

/-- A ratio tending to infinity forces the uniform integer scale to grow. -/
theorem scale_eventually (B : ℕ) (bp : 0<B) : Filter.Tendsto (fun k => rootScale k B bp) Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop.mpr
  intro a
  filter_upwards [Filter.eventually_gt_atTop (B*a^16)] with k hk
  by_contra! small
  have h := (scale_upper k B bp).trans (Nat.mul_le_mul_left B (Nat.pow_le_pow_left small.le 16))
  omega

#print axioms scale_sample
#print axioms scale_upper
#print axioms scale_lower
#print axioms scale_eventually
end Green33AbsoluteCounting

/-! Polynomial bookkeeping for the anchor and exception choices. -/
open Filter
namespace Green33AbsoluteCounting

private theorem eventually_poly (P : ℕ) : ∀ᶠ u : ℕ in atTop, u^P≤2^u := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt P (by norm_num : (1:ℝ)<2)
  filter_upwards [h.eventually_lt_const (by norm_num : (0:ℝ)<1)] with u hu
  have h' := (div_lt_iff₀ (by positivity : 0<(2:ℝ)^u)).mp hu
  exact_mod_cast (show (u:ℝ)^P ≤ (2:ℝ)^u by linarith)

private theorem short_scale (u k B m : ℕ) (up : 0<u) (bp : 0<B) (mp : m≠0)
    (bot : B*u^16≤m*k) (slow : u^(48*m)≤2^u) : (u^16)^(2*B*u^15+1) ≤ 2^k := by
  apply (Nat.pow_le_pow_iff_left mp).mp
  have size : 2*B*u^15+1≤3*B*u^15 := by nlinarith [Nat.mul_pos bp (Nat.pow_pos up (n:=15))]
  calc
    _ ≤ ((u^16)^(3*B*u^15))^m := Nat.pow_le_pow_left (Nat.pow_le_pow_right (Nat.pow_pos up) size) _
    _ = (u^(48*m))^(B*u^15) := by simp only [←pow_mul];congr 1;ring
    _ ≤ (2^u)^(B*u^15) := Nat.pow_le_pow_left slow _
    _ = 2^(B*u^16) := by rw [←pow_mul];congr 1;ring
    _ ≤ 2^(m*k) := Nat.pow_le_pow_right (by decide) bot
    _ = _ := by rw [←pow_mul,Nat.mul_comm]

private theorem overhead (u k B : ℕ) (up : 3≤u) (bp : 0<B) (top : k≤B*u^16)
    (slow : u^1104≤2^u) : (k^2)^(u^8)*(u^16)^(67*B*u^12)≤2^(B*u^15) := by
  have up' : 0<u := by omega
  have u8 : u^8≤B*u^12 := (Nat.pow_le_pow_right up' (by decide : 8≤12)).trans (Nat.le_mul_of_pos_left _ bp)
  have geo : 2*u^8+u^13≤u^15 := by
    calc
      _ ≤ 3*u^13 := by have := Nat.pow_le_pow_right up' (by decide : 8≤13);omega
      _ ≤ u^2*u^13 := Nat.mul_le_mul_right _ (up.trans (Nat.le_self_pow (by decide) u))
      _ = _ := by ring
  have small : (u^32)^(u^8)*(u^16)^(67*B*u^12) ≤ 2^(B*u^13) := by
    calc
      _ ≤ (u^32)^(B*u^12)*(u^16)^(67*B*u^12) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.pow_pos up') u8)
      _ = (u^1104)^(B*u^12) := by simp only [←pow_mul,←pow_add];congr 1;ring
      _ ≤ (2^u)^(B*u^12) := Nat.pow_le_pow_left slow _
      _ = _ := by rw [←pow_mul];congr 1;ring
  have scalar : (B^2)^(u^8)≤2^(2*B*u^8) := by
    calc
      _ ≤ ((2^B)^2)^(u^8) := Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=B)).le 2) _
      _ = _ := by simp only [←pow_mul];congr 1;ring
  calc
    _ ≤ ((B*u^16)^2)^(u^8)*(u^16)^(67*B*u^12) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left top 2) _)
    _ = (B^2)^(u^8)*((u^32)^(u^8)*(u^16)^(67*B*u^12)) := by simp only [mul_pow,←pow_mul];ring
    _ ≤ 2^(2*B*u^8)*2^(B*u^13) := Nat.mul_le_mul scalar small
    _ = 2^(B*(2*u^8+u^13)) := by rw [←pow_add];congr 1;ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left B geo)

private theorem budgets_aux (m : ℕ) (mp : m≠0) :
    ∀ᶠ u : ℕ in atTop,100000≤u ∧ ∀ k B : ℕ,0<B → k≤B*u^16 → B*u^16≤m*k →
      4*B*k≤(B*u^15)^2 ∧ (u^16)^(2*B*u^15+1)≤2^k ∧
      (k^2)^(u^8)*(u^16)^(67*B*u^12)≤2^(B*u^15) := by
  filter_upwards [eventually_ge_atTop 100000,eventually_poly (48*m),eventually_poly 1104] with u big early late
  refine ⟨big,?_⟩
  intro k B bp top bot
  have up : 0<u := by omega
  refine ⟨?_,short_scale u k B m up bp mp bot early,overhead u k B (by omega) bp top late⟩
  calc
    _ ≤ 4*B*(B*u^16) := Nat.mul_le_mul_left _ top
    _ = B^2*(4*u^16) := by ring
    _ ≤ B^2*(u*u^16) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ ≤ B^2*u^30 := Nat.mul_le_mul_left _ (by rw [show u*u^16=u^17 by ring];exact Nat.pow_le_pow_right up (by decide))
    _ = _ := by ring

/-- One threshold for the relative scale works for every group and every error budget. -/
theorem scale_budgets : ∀ᶠ u : ℕ in atTop,100000≤u ∧ ∀ k B : ℕ,0<B → k≤B*u^16 →
    B*u^16≤65536*k → 4*B*k≤(B*u^15)^2 ∧ (u^16)^(2*B*u^15+1)≤2^k ∧
    (k^2)^(u^8)*(u^16)^(67*B*u^12)≤2^(B*u^15) :=
  budgets_aux 65536 (by decide)

#print axioms scale_budgets
end Green33AbsoluteCounting
