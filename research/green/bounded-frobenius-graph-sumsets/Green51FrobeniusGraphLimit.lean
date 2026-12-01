import Green51FrobeniusGraphDensity
import Green51FrobeniusGraphMinimum

/-! # Exact limiting omission density at every fixed Frobenius depth -/

open scoped Pointwise

open Filter Green51FibreBalance Green51CubicOmissions
open scoped Topology Classical

namespace Green51ReducedTrace

variable (K : ℕ → Type*) [∀ n,Field (K n)] [∀ n,CharP (K n) 2]
variable [∀ n,Algebra F (K n)] [∀ n,Fintype (K n)]

theorem minimum_lower (d k : ℕ) (grow : Tendsto (fun n => Fintype.card (K n)) atTop atTop)
    (odd : ∀ n,Algebra.trace F (K n) 1 = 1) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ n in atTop, (1:ℝ)/2^k-ε < (minimum (K n) d k : ℝ)/(Fintype.card (K n):ℝ)^2 := by
  classical
  choose u a b c z value using fun n => minimum_attained (K n) d k
  filter_upwards [omission_lower d k K grow odd u a b c z pos] with n hn
  simpa only [value n] using hn

theorem minimum_limit (d r : ℕ) (m : ℕ → ℕ) (grow : Tendsto m atTop atTop)
    (dim : ∀ n,Module.finrank F (K n) = m n) (odd : ∀ n,Odd (m n)) :
    Tendsto (fun n => (minimum (K n) d (r+1) : ℝ)/
      (((Fintype.card (K n):ℝ)-1)*(Fintype.card (K n):ℝ))) atTop (𝓝 ((1:ℝ)/2^(r+1))) := by
  have card : ∀ n,Fintype.card (K n) = 2^(m n) := fun n => by
    rw [Module.card_eq_pow_finrank (K := F),dim n,ZMod.card]
  have qgrow : Tendsto (fun n => Fintype.card (K n)) atTop atTop :=
    tendsto_atTop_mono (fun n => (Nat.lt_two_pow_self (n := m n)).le.trans_eq (card n).symm) grow
  have trc : ∀ n,Algebra.trace F (K n) 1 = 1 := fun n => odd_trace (dim n) (odd n)
  rw [Metric.tendsto_nhds]
  intro ε pos
  filter_upwards [minimum_lower K d (r+1) qgrow trc pos, grow.eventually_ge_atTop r] with n lower large
  have mpos : m n ≠ 0 := by obtain ⟨j,h⟩ := odd n; omega
  have cardpos : 1 < (2:ℝ)^(m n) := one_lt_pow₀ (by norm_num) mpos
  have denom : 0 < ((2:ℝ)^m n-1)*2^m n := mul_pos (sub_pos.mpr cardpos) (by positivity)
  have raw := minimum_upper (K n) d (dim n) (odd n) large
  have nonzero : 1 ≤ (2:ℕ)^m n := Nat.one_le_two_pow
  have realcap := (Nat.cast_le (α := ℝ)).mpr raw
  push_cast [Nat.cast_sub nonzero] at realcap
  rw [card n,Nat.cast_pow,Nat.cast_ofNat] at lower ⊢
  rw [Real.dist_eq,abs_lt]
  have upper : (minimum (K n) d (r+1):ℝ)/(((2:ℝ)^m n-1)*2^m n) ≤ 1/2^(r+1) := by
    apply (div_le_div_iff₀ denom (by positivity)).mpr
    linarith only [realcap]
  have mono : ((2:ℝ)^m n-1)*2^m n ≤ ((2:ℝ)^m n)^2 := by
    rw [sub_mul,one_mul,pow_two]; linarith only [cardpos]
  have cmp := div_le_div_of_nonneg_left (Nat.cast_nonneg (minimum (K n) d (r+1)) : (0:ℝ) ≤ _) denom mono
  constructor <;> linarith

end Green51ReducedTrace

#print axioms Green51ReducedTrace.minimum_lower
#print axioms Green51ReducedTrace.minimum_limit
