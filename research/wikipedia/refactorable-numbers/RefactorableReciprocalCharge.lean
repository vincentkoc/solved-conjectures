import RefactorableResidualConvolution

/-! The reciprocal mass of the residual class after summing the surplus powers of three. -/
namespace RefactorableNumber.SquareRootCount
open Finset

def core (m : ℕ) : ℕ := m/3^(m.factorization 3)
def surplus (m : ℕ) : ℕ := m.factorization 3-(simpleFactors (core m)).card/2

theorem core_budget {m : ℕ} (hm : 0 < m) (good : residual m) :
    (simpleFactors (core m)).card ≤ 2*m.factorization 3+1 := by
  have cop := (Nat.coprime_ordCompl Nat.prime_three hm.ne').pow_left (m.factorization 3)
  have eq := simple_mul (pow_ne_zero _ (by decide : (3:ℕ)≠0)) (Nat.ordCompl_pos 3 hm.ne').ne' cop
  rw [Nat.ordProj_mul_ordCompl_eq_self] at eq
  have sub : simpleFactors (core m) ⊆ simpleFactors m := by
    rw [eq]; exact subset_union_right
  exact (card_le_card sub).trans good

theorem reconstruct {m : ℕ} (hm : 0 < m) (good : residual m) :
    3^(surplus m+(simpleFactors (core m)).card/2)*core m=m := by
  have j := core_budget hm good
  have ex : surplus m+(simpleFactors (core m)).card/2=m.factorization 3 := by
    unfold surplus; omega
  rw [ex]
  exact Nat.ordProj_mul_ordCompl_eq_self _ _

theorem reciprocal_charge {m : ℕ} (hm : 0 < m) (good : residual m) {z : ℝ}
    (hz : 0 < z) (small : z ≤ 1) (bal : z^2=(3:ℝ)⁻¹) :
    1/(m:ℝ) ≤ z⁻¹*(factorWeight z (core m)/core m)*((3:ℝ)⁻¹)^(surplus m) := by
  have j := core_budget hm good
  have budget : (simpleFactors (core m)).card+2*surplus m ≤ 2*m.factorization 3+1 := by
    unfold surplus; omega
  have decay := pow_le_pow_of_le_one hz.le small budget
  simp only [pow_add,pow_mul,pow_one,bal] at decay
  have bp : 0 < core m := Nat.ordCompl_pos 3 hm.ne'
  have coreEq : (3:ℝ)^(m.factorization 3)*(core m:ℝ)=(m:ℝ) := by
    exact_mod_cast (Nat.ordProj_mul_ordCompl_eq_self m 3)
  rw [weight_apply _ bp.ne',← coreEq]
  calc
    _ = (z⁻¹/(core m:ℝ))*(((3:ℝ)⁻¹)^(m.factorization 3)*z) := by
      simp only [div_eq_mul_inv,mul_inv_rev,inv_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left decay (by positivity)
    _ = _ := by ring

#print axioms RefactorableNumber.SquareRootCount.reconstruct
#print axioms RefactorableNumber.SquareRootCount.reciprocal_charge
end RefactorableNumber.SquareRootCount
