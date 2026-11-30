import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Tactic

/-! The first residue of a two-power binomial on an open dyadic unit ball. -/
namespace CunninghamChain.JonesFactorCounting
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem wild_binomial_error (two : 0<‖(2:K)‖) {y : K} (small : ‖y‖<1) (h : ℕ) :
    ‖(1+y)^(2^h)-1‖<1 ∧ ‖((1+y)^(2^h)-1)-y^(2^h)‖<‖(2:K)‖ := by
  have two_le : ‖(2:K)‖≤1 := by simpa [one_add_one_eq_two] using IsUltrametricDist.norm_add_le_max (1:K) 1
  induction h with
  | zero => simpa using And.intro small two
  | succ h ih =>
    let a := (1+y)^(2^h)-1
    let b := y^(2^h)
    have ap : ‖a‖<1 := ih.1
    have bp : ‖b‖<1 := by
      dsimp [b];rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) small (by positivity)
    have next : (1+y)^(2^(h+1))-1=a^2+2*a := by
      dsimp [a];rw [pow_succ (2:ℕ),pow_mul];ring
    have double : ‖(2:K)*a‖<‖(2:K)‖ := by
      rw [norm_mul];simpa using mul_lt_mul_of_pos_left ap two
    rw [next]
    constructor
    · apply (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt ?_ (double.trans_le two_le))
      rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) ap (by decide)
    · have sum : ‖a+b‖≤1 := (IsUltrametricDist.norm_add_le_max ..).trans (max_le ap.le bp.le)
      have err : ‖(a-b)*(a+b)‖<‖(2:K)‖ := by
        rw [norm_mul]
        calc _ ≤ ‖a-b‖*1 := mul_le_mul_of_nonneg_left sum (norm_nonneg _)
             _ < _ := by simpa using ih.2
      rw [show y^(2^(h+1))=b^2 by dsimp [b];rw [pow_succ (2:ℕ),pow_mul],
        show a^2+2*a-b^2=(a-b)*(a+b)+2*a by ring]
      exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt err double)

theorem wild_binomial_radius (two : 0<‖(2:K)‖) {u : K} (near : ‖u-1‖<1) (h : ℕ)
    (eq : ‖u^(2^h)-1‖=‖(2:K)‖) : ‖u-1‖^(2^h)=‖(2:K)‖ := by
  let a := u^(2^h)-1
  let b := (u-1)^(2^h)
  have err := (wild_binomial_error two near h).2
  rw [show 1+(u-1)=u by ring] at err
  change ‖a-b‖<‖(2:K)‖ at err
  have actual : ‖a‖=‖(2:K)‖ := eq
  have lt : ‖-(a-b)‖<‖a‖ := by rwa [norm_neg,actual]
  rw [←norm_pow]
  change ‖b‖=_
  rw [show b=a+ -(a-b) by ring,IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm lt.ne',
    max_eq_left lt.le,actual]

#print axioms wild_binomial_error
#print axioms wild_binomial_radius
end CunninghamChain.JonesFactorCounting
