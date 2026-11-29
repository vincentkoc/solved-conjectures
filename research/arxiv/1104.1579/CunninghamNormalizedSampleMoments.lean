import CunninghamProjectionVarianceLimit
import CunninghamFiniteTransforms

/-! Normalized finite laws for the prime sample and the independent
unit model. For fixed order the moment discrepancy tends to zero. -/
namespace CunninghamChain.OrbitMoments
open Finset Filter Topology Real PrivateFactors PrimeSeedSieve ElliottHalberstamConjecture
open scoped Classical
noncomputable section

def scale (x : ℕ) : ℝ := √(loglogN x)
theorem scale_top : Tendsto scale atTop atTop := tendsto_sqrt_atTop.comp loglog_top

def seedWeight (x : ℕ) (_ : x.primesLE) : ℝ := (x.primeCounting:ℝ)⁻¹
def drawWeight {H h x : ℕ} (ω : UnitDraw (Window H h x)) := ∏ q,unitWeight (Window H h x) q (ω q)

theorem seed_weight_one {x : ℕ} (hx : 2≤x) : ∑ p : x.primesLE,seedWeight x p=1 := by
  have pp : x.primeCounting≠0 := fun v => by have := Nat.primeCounting_eq_zero_iff.mp v;omega
  simp [seedWeight,Nat.primesLE_card_eq_primeCounting,pp]

theorem draw_weight_nonneg {H h x : ℕ} (ω : UnitDraw (Window H h x)) : 0≤drawWeight ω :=
  prod_nonneg fun q _ => by dsimp [unitWeight];positivity

theorem seed_moment (x j : ℕ) (X : ℕ→ℝ) :
    moment (seedWeight x) (fun p => X p / scale x) j=
      ((∑ p∈x.primesLE,(X p)^j)/(x.primeCounting:ℝ))/scale x^j := by
  simp only [moment,seedWeight,div_pow,←mul_div_assoc,←sum_div,←mul_sum]
  rw [sum_coe_sort x.primesLE (fun p => X p^j)]
  ring

private theorem univ_independent {A : Type*} (i j : Fintype A) : @univ A i=@univ A j :=
  congrArg (@univ A) (Subsingleton.elim i j)

theorem draw_moment {H h x : ℕ} (j : ℕ) (X : UnitDraw (Window H h x)→ℝ) :
    moment drawWeight (fun ω => X ω / scale x) j=
      unitAverage (Window H h x) (fun ω => X ω^j)/scale x^j := by
  simp only [moment,div_pow,←mul_div_assoc,←sum_div,unitAverage,productAverage,drawWeight]
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  exact univ_independent _ _

theorem normalized_transfer (bv : BombieriVinogradov) {ι : Type*} [Fintype ι]
    (a : ι→ℝ) (b : ι→Bool) (i : ι→ℕ) (H k h : ℕ) (hi : ∀ j,i j∈Icc 1 H) (hk : 4*(k+1)≤h) :
    Tendsto (fun x : ℕ => moment (seedWeight x) (fun p => truncated a b i H h x p/scale x) k-
      moment drawWeight (fun ω => simulated a b i H h x ω/scale x) k) atTop (𝓝 0) := by
  simp_rw [seed_moment,draw_moment,←sub_div]
  let gap (x : ℕ) := (∑ p∈x.primesLE,(truncated a b i H h x p)^k)/(x.primeCounting:ℝ)-
    unitAverage (Window H h x) (fun ω => (simulated a b i H h x ω)^k)
  have small : Tendsto gap atTop (𝓝 0) := truncated_transfer bv a b i H k h hi hk
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ (tendsto_zero_iff_norm_tendsto_zero.mp small)
  filter_upwards [scale_top.eventually_ge_atTop 1] with x hx
  change ‖gap x/scale x^k‖≤‖gap x‖
  rw [norm_div,Real.norm_eq_abs (scale x^k),abs_of_nonneg (pow_nonneg (by linarith) _)]
  exact div_le_self (norm_nonneg _) (one_le_pow₀ hx)

#print axioms seed_weight_one
#print axioms normalized_transfer
end
end CunninghamChain.OrbitMoments
