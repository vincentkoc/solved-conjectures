import Green53DirectionalPeriods

/-! # The expected weight after one common direction is at most half the current weight -/

open scoped Pointwise

open Finset Green53PolynomialColours
open scoped Classical
namespace Green53CommonShiftSpace

local notation "F" => ZMod 2
variable {U : Type*} [AddCommGroup U] [Module F U] [Fintype U]

theorem period_count_bound (f : U → F) (d : ℕ) :
    (univ.filter (fun a => a ∈ periods f)).card * 2^(effective_degree f d) ≤ Fintype.card U := by
  classical
  let P := periods f
  have cnt : (univ.filter (fun a => a ∈ periods f)).card = Nat.card P := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype _).symm
  rw [cnt,← Nat.card_eq_fintype_card,Module.natCard_eq_pow_finrank (K := F) (V := U),
    Module.natCard_eq_pow_finrank (K := F) (V := P),Nat.card_zmod,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have dim := P.finrank_quotient_add_finrank
  have le : effective_degree f d ≤ Module.finrank F (U ⧸ P) := min_le_right _ _
  omega

theorem period_weight_average {f : U → F} {d : ℕ} (deg : Degree d f) :
    2*(∑ a,period_weight (step f a) (budget f d a)) ≤ Fintype.card U * period_weight f d := by
  classical
  let p := 2^(effective_degree f d)
  have one (a : U) : 2*period_weight (step f a) (budget f d a)+1 ≤
      period_weight f d + (if a ∈ periods f then p else 0) := by
    by_cases h : changes f a
    · rw [if_neg (fun e => (mem_periods_iff f a).mp e h),add_zero]
      exact period_weight_drop deg h
    · have hp := Nat.two_pow_pos (effective_degree f d)
      simp only [step,budget,if_neg h,if_pos ((mem_periods_iff f a).mpr h),period_weight,p]
      omega
  have sum := sum_le_sum (s := (univ : Finset U)) (fun a _ => one a)
  have corr : (∑ a : U, if a ∈ periods f then p else 0) =
      (univ.filter (fun a => a ∈ periods f)).card * p := by
    rw [← Finset.sum_filter]
    simp
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,corr,sum_const,sum_const,card_univ,
    smul_eq_mul,smul_eq_mul,mul_one] at sum
  have le := period_count_bound f d
  change _ * p ≤ _ at le
  omega

theorem common_period_step {ι : Type*} [Fintype ι] (f : ι → U → F) (d : ι → ℕ)
    (deg : ∀ i,Degree (d i) (f i)) :
    ∃ a, 2*(∑ i,period_weight (step (f i) a) (budget (f i) (d i) a)) ≤ ∑ i,period_weight (f i) (d i) := by
  classical
  have count := sum_le_sum (s := (univ : Finset ι)) (fun i _ => period_weight_average (deg i))
  rw [← mul_sum,← mul_sum,sum_comm] at count
  by_contra! bad
  have larger := sum_lt_sum_of_nonempty (s := (univ : Finset U)) univ_nonempty (fun a _ => bad a)
  rw [sum_const,card_univ,smul_eq_mul,← mul_sum] at larger
  omega

end Green53CommonShiftSpace

#print axioms Green53CommonShiftSpace.period_count_bound
#print axioms Green53CommonShiftSpace.period_weight_average
#print axioms Green53CommonShiftSpace.common_period_step
