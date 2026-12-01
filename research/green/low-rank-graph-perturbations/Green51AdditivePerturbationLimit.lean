import Green51RankLimitedGraphMinimum
import Green51FrobeniusGraphLimit

/-! # sharp least omitted density when the joint shear rank grows -/

open scoped Pointwise

open Filter Green51FibreBalance Green51CubicOmissions
open scoped Classical Topology

namespace Green51CompressedCubicRows

variable (K : ℕ → Type*) [∀ n,Field (K n)] [∀ n,CharP (K n) 2]
variable [∀ n,Algebra F (K n)] [∀ n,Fintype (K n)]

theorem least_lower (r k : ℕ) (R m : ℕ → ℕ) (dim : ∀ n,Module.finrank F (K n)=m n)
    (odd : ∀ n,Algebra.trace F (K n) 1=1) (gap : Tendsto (fun n => m n-R n*2^(r+3)) atTop atTop)
    {ε : ℝ} (pos : 0 < ε) : ∀ᶠ n in atTop,(1:ℝ)/2^k-ε < (least (K n) r k (R n):ℝ)/(Fintype.card (K n):ℝ)^2 := by
  classical
  choose u a b c L z rank val using fun n => least_attained (K n) r k (R n)
  have actualGap : Tendsto (fun n => m n-Module.finrank F (L n).range*2^(r+3)) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.sub_le_sub_left (Nat.mul_le_mul_right _ (rank n)) _) gap
  filter_upwards [omission_lower r k K m dim odd u a b c L z actualGap pos] with n hn
  rwa [val n] at hn

theorem least_limit (r k : ℕ) (R m : ℕ → ℕ) (dim : ∀ n,Module.finrank F (K n)=m n)
    (odd : ∀ n,Odd (m n)) (gap : Tendsto (fun n => m n-R n*2^(r+3)) atTop atTop) :
    Tendsto (fun n => (least (K n) r (k+1) (R n):ℝ)/(((Fintype.card (K n):ℝ)-1)*(Fintype.card (K n):ℝ)))
      atTop (𝓝 ((1:ℝ)/2^(k+1))) := by
  have grow : Tendsto m atTop atTop := tendsto_atTop_mono (fun n => Nat.sub_le _ _) gap
  have upper := Green51ReducedTrace.minimum_limit K (r+1) k m grow dim odd
  have traceOne := fun n => odd_trace (dim n) (odd n)
  rw [Metric.tendsto_nhds]
  intro ε pos
  have margin : (1:ℝ)/2^(k+1) < 1/2^(k+1)+ε := lt_add_of_pos_right _ pos
  filter_upwards [least_lower K r (k+1) R m dim traceOne gap pos,upper.eventually_lt_const margin] with n lower upperBound
  have q : (1:ℝ) < (Fintype.card (K n):ℝ) := by exact_mod_cast Fintype.one_lt_card
  have den : 0 < ((Fintype.card (K n):ℝ)-1)*(Fintype.card (K n):ℝ) := by positivity
  have cmp : ((Fintype.card (K n):ℝ)-1)*(Fintype.card (K n):ℝ) ≤ (Fintype.card (K n):ℝ)^2 := by
    rw [sub_mul,one_mul,pow_two]; linarith only [q]
  have low := lower.trans_le (div_le_div_of_nonneg_left (Nat.cast_nonneg _) den cmp)
  have hle : (least (K n) r (k+1) (R n):ℝ) ≤ (Green51ReducedTrace.minimum (K n) (r+1) (k+1):ℝ) := by
    exact_mod_cast least_le_unperturbed (K n) r (k+1) (R n)
  have hlt := (div_le_div_of_nonneg_right hle den.le).trans_lt upperBound
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [low,hlt]

end Green51CompressedCubicRows

#print axioms Green51CompressedCubicRows.least_lower
#print axioms Green51CompressedCubicRows.least_limit
